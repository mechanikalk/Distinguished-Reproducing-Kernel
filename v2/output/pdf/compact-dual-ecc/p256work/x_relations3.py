from p256lib import *
# The bidegree-2 relation for x_k and x_{k+m} has the symmetric form:
# c00 + c01(u+v) + c02(u^2+v^2) + c11 uv + c12 uv(u+v) + c22 u^2v^2=0.
# The coefficients depend on m. Maybe they are simple functions of x_m and
# y_m, and the relation is the standard addition formula. Let's compare
# c02, c12, c22, etc. across m. c22=1 always. c02, c11, c12, c01, c00 are
# functions of m. We can derive them from x_m and y_m.
# For translation by a fixed point R=(x_R,y_R), the x-coordinate relation
# between u=x(P) and v=x(P+R) is:
# (u+v+x_R)(u-v)^2? Let's derive.
# The group law gives x(P+R)=lambda^2-u-x_R with lambda=(y_R-y)/(x_R-u).
# Similarly x(P-R)=lambda'^2-u-x_R with lambda'=(y_R+y)/(x_R-u).
# The sum and product of v1=x(P+R), v2=x(P-R) are rational functions of u.
# Eliminating y gives a quadratic in v with coefficients depending on x_R,y_R.
# The relation is symmetric and biquadratic. It might be:
# (v-u)^2 (u+v+x_R) - 2(u+v)(u x_R+a) - ... = 0.
# Let's derive using the chord relation. For P=(u,y), R=(r,s), the line
# through P,R has slope m=(s-y)/(r-u). The x-coordinate of P+R is
# v=m^2-u-r. The third intersection T=-(P+R) has x=v. The line equation
# is Y=mX+c with c=y-mu. The cubic y^2=x^3+a x+b intersects at u,r,v.
# For the reflected point, we have v=m^2-u-r. Also, the x-coordinates of
# the three intersection points satisfy u+r+v=m^2. For P-R, the slope is
# m'=(s+y)/(r-u), and v'=m'^2-u-r.
# Eliminating y between v and v' gives a relation. The sum v+v' and product
# vv' can be expressed in terms of u,r,s,a,b. Let's use symbolic algebra
# manually or with a custom polynomial elimination.
# We can use resultants with sympy unavailable, but we can implement
# polynomial arithmetic in y or use the relation from the *division
# polynomial*. Alternatively, we can infer the coefficients from x_R,y_R by
# evaluating the relation at specific points.
# The relation is symmetric in u,v and has the form:
# c00+c01(u+v)+c02(u^2+v^2)+c11 uv+c12 uv(u+v)+u^2v^2=0.
# This is a *biquadratic* with no u^2 v^0? It has c02 u^2 and c02 v^2,
# c12 u^2 v and c12 u v^2, and c22 u^2v^2. It can be rewritten as:
# (uv + A(u+v) + B)^2 + ...? Maybe it's a *symmetric biquadratic* that
# factors over an extension.
# For m=1, the coefficients might match the *D map* or the *L map*. The
# relation for x_k and x_{k+1} is just the group law, and it may be
# equivalent to the *Semaev summation polynomial* for 3 points. Semaev's
# f_3(x_1,x_2,x_3)=0 for x_1+x_2+x_3=0 is:
# (x_1 x_2+x_1 x_3+x_2 x_3+a)^2 - 4(x_1+x_2+x_3)(x_1x_2x_3-b)-4a b? Let's
# recall: f_3 = (x1 x2+x1 x3+x2 x3 - a)^2 - 4(x1+x2+x3)(x1x2x3+b) - 4a(x1x2+x1x3+x2x3)? Something like that.
# Our relation is between x_k and x_{k+1}, with G fixed, so it's the
# *summation polynomial* for P, G, -(P+G): x_P=x_k, x_G=x_1, x_{P+G}=x_{k+1}.
# It is the Semaev f_3 polynomial with x_3=x_{k+1} and x_2=x_1. That is a
# known relation of degree 2 in each variable. So the relation is not new;
# it's the Semaev summation polynomial. This is important: Semaev's
# summation polynomials are used in index calculus for ECDLP. The relation
# we found is exactly the kind of relation used in summation-polynomial
# attacks. Maybe the user's intuition about "randomness" is about using
# these relations for index calculus. We can explore whether the relation
# can be used to build a *relation system* with a factor base, and whether
# it gives a target reduction.
# Semaev's f_3 for P-256 is:
# f_3(x1,x2,x3) = (x1 x2 + x1 x3 + x2 x3 + a)^2 - 4(x1+x2+x3)(x1 x2 x3 + b) - 4a(x1 x2+x1 x3+x2 x3)? We need to derive it.
# Let's derive it for our curve and compare to the fitted relation. The
# relation between u=x_k and v=x_{k+1} for fixed x_1=x(G) should be the
# Semaev polynomial f_3(u,x_1,v)=0, which is degree 2 in u and v. We can
# compute the Semaev polynomial by eliminating y from the group law, or
# use the known formula. Let's derive it with symbolic algebra using custom
# polynomials in x1,x2,x3.
# For three points P1,P2,P3 with P1+P2+P3=O, the Semaev f_3 is:
# f_3(x1,x2,x3) = (x1 x2 + x1 x3 + x2 x3 + a)^2 - 4(x1+x2+x3)(x1 x2 x3 + b) - 4a(x1 x2+x1 x3+x2 x3) - 4? Let's derive.
# If P1+P2+P3=O, then P3=-(P1+P2), so x3=x(P1+P2). The slope lambda for
# P1+P2 satisfies lambda^2=x1+x2+x3. Also, the line through P1,P2 has
# equation y=lambda x+mu, and the cubic roots x1,x2,x3 satisfy:
# x^3 - lambda^2 x^2 + (a-2 lambda mu)x + (b-mu^2)=0? Because (lambda x+mu)^2
# = x^3+a x+b -> x^3-lambda^2 x^2+(a-2 lambda mu)x+(b-mu^2)=0. The roots
# are x1,x2,x3 (the third intersection is P3'=-P3, which has the same x3).
# So:
# x1+x2+x3=lambda^2,
# x1x2+x1x3+x2x3=a-2 lambda mu,
# x1x2x3=mu^2-b.
# Then (x1x2+x1x3+x2x3-a)^2 = 4 lambda^2 mu^2 = 4(x1+x2+x3)(x1x2x3+b).
# So f_3=(s2-a)^2-4 s1 (p3+b), where s1=x1+x2+x3, s2=x1x2+x1x3+x2x3,
# p3=x1x2x3. This is the Semaev polynomial. Good.
# Our relation for u=x_k, v=x_{k+1}, x1=x(G) should be f_3(u,x1,v)=0:
# (u x1+u v+x1 v - a)^2 - 4(u+x1+v)(u x1 v+b)=0.
# This is degree 2 in u and v, symmetric in all three. Our fitted relation
# is symmetric in u,v but not necessarily in x1 (x1 is fixed). It should
# match up to a constant factor. Let's verify by comparing coefficients.
# Expand f_3(u,x1,v):
# Let A=x1. s2=A(u+v)+uv. s1=u+v+A. p3=A u v.
# f=(A(u+v)+uv-a)^2 -4(u+v+A)(A u v+b).
# Expand: (uv+A u+A v-a)^2 -4A u v(u+v)-4b(u+v)-4A b.
# This has terms: u^2v^2 + A^2 u^2 + A^2 v^2 + a^2 + 2A u^2 v + 2A u v^2
# -2a uv + 2A^2 uv -2aA u -2aA v -4A u^2 v -4A u v^2 -4b u -4b v -4A b.
# Wait, this has u^2 v terms with coefficients 2A-4A=-2A, and u v^2 -2A,
# so the c12 coefficient is -2A, but our fitted c12=189129... is not -2*x1.
# Maybe the Semaev polynomial uses x3 = -x_{k+1}? No, x is the same. Or
# maybe our fitted relation is not f_3 but a different relation because the
# fit found a different nullspace vector? The nullspace for bidegree 2 has
# dimension 1 (9 coefficients, 8 independent), so it should be unique up to
# scale. Our relation has c22=1, and f_3 also has u^2v^2 coefficient 1, so
# we can compare directly. Let's evaluate f_3 for u=x_k,v=x_{k+1},A=x1 and
# see if it's zero. If it is, the coefficients should match. Our fitted
# c01 etc. may actually match the expansion; c12 from f_3 is the
# coefficient of u^2 v and u v^2: from the expansion, 2A-4A=-2A. Our c12=
# 189129... is not -2A mod P? Let's check -2*x1 mod P.
x1=G[0]
print('x1',x1)
print('-2x1',(-2*x1)%P)
print('c12',18912966622543345244592276443811745124560244363206818203845469874702288583379)
# Maybe the fitted relation is f_3 with a different sign for a or b, or the
# coefficients are not what we think because the monomial ordering in the
# fit was [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)] and the
# vec mapping is correct. c12 is the coefficient of u v^2 (i=1,j=2), and
# c21 is the coefficient of u^2 v (i=2,j=1), both 189129..., so it is symmetric.
# f_3 expansion coefficient of u v^2: 2A-4A=-2A, and u^2 v: 2A-4A=-2A.
# So c12 should be -2A. It isn't. Maybe f_3 uses x3=-? Let's directly
# evaluate f_3 for a few k to see if it vanishes.
def f3(x1,x2,x3):
 s1=x1+x2+x3;s2=x1*x2+x1*x3+x2*x3;p3=x1*x2*x3
 return (s2*s2-4*s1*p3)%P
for k in range(1,5):
 u=mul(k)[0];v=mul(k+1)[0]
 print(k,f3(u,G[0],v))
