from p256lib import *
# Construct the 5-isogeny map and pullback of f3'. We need the map
# coefficients. The kernel polynomial is K5=x^2+a1 x+a0. The map is
# X=x+sum_{i=1}^2 [t_i/(x-r_i)+u_i/(x-r_i)^2] over Fp2. To get a rational
# map, combine the two roots. We can compute the map symbolically in terms
# of the roots and use symmetric functions. But for the cost model, we can
# estimate the numerator degree and term count without explicit
# coefficients: degree 10 in each variable, up to 1331 terms. The pullback
# may factor into f3 times a degree-8 polynomial over Fp. Over Fp2, it may
# split into 5 biquadratic relations. We can verify this by constructing
# the map over Fp2 and evaluating the pullback at random points, then
# checking the factorization. But the map coefficients require the roots
# of K5 in Fp2. We can find them: K5 discriminant must be a square in Fp2.
# Implement Fp2 sqrt and root finding.
K5=[15894809906659832472723356488399413554060767205123056105147945179796259221627,15578514145357752967520566999313430880106453970720311248145620107186536777138,1]
def fadd(u,v):return ((u[0]+v[0])%P,(u[1]+v[1])%P)
def fmul(u,v):return ((u[0]*v[0]-u[1]*v[1])%P,(u[0]*v[1]+u[1]*v[0])%P)
def finv(u):
 d=(u[0]*u[0]+u[1]*u[1])%P;di=inv(d);return (u[0]*di%P,-u[1]*di%P)
def fdiv(u,v):return fmul(u,finv(v))
def fsqrt(u):
 # Fp2 sqrt: try a+bi with b=0 if u is square in Fp; otherwise use
 # (a+bi)^2=u. For p ≡ 3 mod 4, a formula exists. Let u=a+bi. If b=0,
 # sqrt(a) in Fp. If b != 0, compute norm and use the formula.
 if u[1]==0:
  if chi(u[0])==1:return (sqrt(u[0]),0)
  return (0,pow(u[0],(P+1)//4,P))
 # general: x = sqrt((a+sqrt(a^2+b^2))/2), y=b/(2x)
 norm=(u[0]*u[0]+u[1]*u[1])%P
 sn=sqrt(norm)
 two_inv=inv(2)
 x2=(u[0]+sn)*two_inv%P
 if chi(x2)!=1:x2=(u[0]-sn)*two_inv%P
 x=sqrt(x2)
 y=u[1]*inv(2*x)%P
 return (x,y)
# roots of x^2+a1 x+a0
a1,a0=K5[1],K5[0]
disc=(a1*a1-4*a0)%P
sd=fsqrt((disc,0))
r1=((-a1+sd[0])*inv(2)%P,sd[1]*inv(2)%P)
r2=((-a1-sd[0])*inv(2)%P,-sd[1]*inv(2)%P)
print('roots',r1,r2)
print('root check',fadd(fadd(fmul(r1,r1),(a1*r1[0]%P,a1*r1[1]%P)),(a0,0)))
# map X=x+sum t_i/(x-r_i)+u_i/(x-r_i)^2, t_i=6r_i^2+2a, u_i=4f(r_i)
def f3_2(u,v,w):
 s1=fadd(fadd(u,v),w)
 s2=fadd(fadd(fmul(u,v),fmul(u,w)),fmul(v,w))
 p3=fmul(fmul(u,v),w)
 return fadd(fmul(fadd(s2,(-A%P,0)),fadd(s2,(-A%P,0))),fmul((-4%P,0),fadd(p3,(B,0))))
def phiX(x,rs):
 X=(x,0)
 for r in rs:
  t=(6*r[0]*r[0]-6*r[1]*r[1]+2*A)%P
  tt=(12*r[0]*r[1])%P
  f=(r[0]**3-3*r[0]*r[1]**2+A*r[0]+B)%P
  fi=(3*r[0]**2*r[1]-r[1]**3+A*r[1])%P
  u=(4*f)%P;ui=(4*fi)%P
  X=fadd(X,fdiv((t,tt),(x-r[0],-r[1])))
  X=fadd(X,fdiv((u,ui),fmul((x-r[0],-r[1]),(x-r[0],-r[1]))))
 return X
# pullback numerator: evaluate at random x,y,z and see if it vanishes when
# x+y+z=O? For f3 pullback, if X,Y,Z are images of u,v,w with u+v+w=O,
# then f3'(X,Y,Z)=0. Test on multiples.
for k in range(1,10):
 u=mul(k)[0];v=mul(k+1)[0];w=mul(k+2)[0]
 X=phiX(u,[r1,r2]);Y=phiX(v,[r1,r2]);Z=phiX(w,[r1,r2])
 # codomain f3 with a5,b5
 a5=23643462309635287340016905673684259979745174726766287203780741213355282164398
 b5=46026778009794976779385698901038426309522042671564328240958685554714847405974
 s1=fadd(fadd(X,Y),Z);s2=fadd(fadd(fmul(X,Y),fmul(X,Z)),fmul(Y,Z));p3=fmul(fmul(X,Y),Z)
 val=fadd(fmul(fadd(s2,(-a5%P,0)),fadd(s2,(-a5%P,0))),fmul((-4%P,0),fadd(p3,(b5,0))))
 print(k,val)
