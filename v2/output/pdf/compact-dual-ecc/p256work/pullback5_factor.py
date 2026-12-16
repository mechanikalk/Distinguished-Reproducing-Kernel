from p256lib import *
import pickle,random
# Build the 5-isogeny map over Fp2 with roots r1,r2, and pullback of f3'.
# Since the map is X=N/D with N degree 5, D degree 4, and f3' is degree 2
# in each variable, the pullback numerator has degree 10 in each variable.
# We'll compute it symbolically over Fp2 using polynomial arithmetic in 3
# variables. Then we'll factor out f3 (degree 2) to get Q degree 8, and
# test whether Q factors further over Fp2.
def fadd(u,v):return ((u[0]+v[0])%P,(u[1]+v[1])%P)
def fmul(u,v):return ((u[0]*v[0]-u[1]*v[1])%P,(u[0]*v[1]+u[1]*v[0])%P)
def finv(u):
 d=(u[0]*u[0]+u[1]*u[1])%P;di=inv(d);return (u[0]*di%P,-u[1]*di%P)
def fdiv(u,v):return fmul(u,finv(v))
def fsqrt(u):
 if u[1]==0:
  if chi(u[0])==1:return (sqrt(u[0]),0)
  return (0,pow(u[0],(P+1)//4,P))
 norm=(u[0]*u[0]+u[1]*u[1])%P;sn=sqrt(norm);ti=inv(2)
 x2=(u[0]+sn)*ti%P
 if chi(x2)!=1:x2=(u[0]-sn)*ti%P
 x=sqrt(x2);y=u[1]*inv(2*x)%P
 return (x,y)
K5=[15894809906659832472723356488399413554060767205123056105147945179796259221627,15578514145357752967520566999313430880106453970720311248145620107186536777138,1]
a1,a0=K5[1],K5[0];sd=fsqrt(((a1*a1-4*a0)%P,0))
r1=((-a1+sd[0])*inv(2)%P,sd[1]*inv(2)%P)
r2=((-a1-sd[0])*inv(2)%P,-sd[1]*inv(2)%P)
a5=23643462309635287340016905673684259979745174726766287203780741213355282164398
b5=46026778009794976779385698901038426309522042671564328240958685554714847405974
# Map X=N/D where N,D are polynomials over Fp2 in x. Compute N,D by
# summing the two kernel contributions with a common denominator.
# For one root r: t/(x-r)+u/(x-r)^2 = [t(x-r)+u]/(x-r)^2.
# N_i=(t_i x + (u_i-t_i r_i)), D_i=(x-r_i)^2.
# Sum N1/D1+N2/D2 = (N1 D2+N2 D1)/(D1 D2), plus x.
def kernel_map(r):
 t=(6*r[0]*r[0]-6*r[1]*r[1]+2*A)%P;ti=(12*r[0]*r[1])%P
 f=(r[0]**3-3*r[0]*r[1]**2+A*r[0]+B)%P
 fi=(3*r[0]**2*r[1]-r[1]**3+A*r[1])%P
 u=(4*f)%P;ui=(4*fi)%P
 # N_i=t_i x+(u_i-t_i r_i)
 c0=fadd((u,ui),(-fmul((t,ti),r)[0]%P,-fmul((t,ti),r)[1]%P))
 return [(c0),(t,ti)],[(fmul(r,r)[0]%P,fmul(r,r)[1]%P),(-2*r[0]%P,-2*r[1]%P),(1,0)]
N1,D1=kernel_map(r1);N2,D2=kernel_map(r2)
def pmul(a,b):
 r=[(0,0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=fadd(r[i+j],fmul(x,y))
 return r
def padd(a,b):
 n=max(len(a),len(b));r=[(0,0)]*n
 for i in range(n):
  x=a[i] if i<len(a) else (0,0);y=b[i] if i<len(b) else (0,0)
  r[i]=fadd(x,y)
 return r
N=padd(pmul(N1,D2),pmul(N2,D1));D=pmul(D1,D2)
# add x: N=N+x*D
xD=[(0,0)]+D
N=padd(N,xD)
print('N deg',len(N)-1,'D deg',len(D)-1)
# Trim leading zeros
while len(N)>1 and N[-1]==(0,0):N.pop()
while len(D)>1 and D[-1]==(0,0):D.pop()
print('N',N);print('D',D)
# Save for pullback
with open('map5.pkl','wb') as f:pickle.dump((N,D),f)
# Verify map on G: X=N/D
def ev(poly,x):
 r=(0,0)
 for c in reversed(poly):r=fadd(fmul(r,x),c)
 return r
X=fdiv(ev(N,(G[0],0)),ev(D,(G[0],0)))
print('X(G)',X)
# Check if X(G) matches the earlier 5-isogeny codomain point? We don't
# have phi(G) recorded, but we can check on curve a5,b5: need y too. X
# should be x-coordinate of a point on E5, so f(X) should be square in Fp2
# or the x-coordinate is valid regardless (every x has a y in Fp2).
# Pullback f3' numerator: f3'(N_u/D_u,N_v/D_v,N_w/D_w)*D_u^2 D_v^2 D_w^2.
# Since f3' has degree 2 in each variable and N/D degree 5/4, numerator
# degree 10. We can evaluate the pullback at random points to verify it
# vanishes for triples with u+v+w=O. To factor, we need symbolic
# polynomial arithmetic. We can compute the pullback numerator as a
# trivariate polynomial with coefficients in Fp2 using dicts. N has degree
# 5, D degree 4. The terms are manageable (11^3=1331).
def f3p(u,v,w,a,b):
 s1=fadd(fadd(u,v),w)
 s2=fadd(fadd(fmul(u,v),fmul(u,w)),fmul(v,w))
 p3=fmul(fmul(u,v),w)
 return fadd(fmul(fadd(s2,(-a%P,0)),fadd(s2,(-a%P,0))),fmul((-4%P,0),fadd(p3,(b,0))))
# For random u,v,w, evaluate N/D and f3p, then verify relation when
# u+v+w=O? We can test on actual points: u=x([k]G), v=x([k+1]G),
# w=x([k+2]G) with signs chosen so P+Q+R=O. For x-only, the sign of w is
# determined by P+Q; we can use the curve points and check the codomain
# f3' relation directly with X-only? The f3' relation needs the correct
# signs of the points. We can compute the actual phi(P) y-coordinate, or
# use the fact that for P,Q,R with P+Q+R=O, the x-coordinates satisfy f3.
# For the pullback, if we take u=x(P),v=x(Q),w=x(R) with P+Q+R=O, then
# the relation holds. Our map X is x-only and doesn't depend on signs, so
# we can test with u=x([k]G),v=x([k+1]G),w=x([k+2]G) where
# [k]G+[k+1]G-[k+2]G=O? x([k+2]G) is the same as x(-[k+2]G), so yes.
# Compute pullback numerator at random u,v,w symbolically via polynomial
# arithmetic: f3p(Nu/Du,Nv/Dv,Nw/Dw)*Du^2 Dv^2 Dw^2.
# Since f3p is quadratic in each variable, the numerator is:
# (s2-a)^2 Du^2 Dv^2 Dw^2 -4 s1 (p3+b) Du^2 Dv^2 Dw^2, where
# s2=NuNv/(DuDv)+NuNw/(DuDw)+NvNw/(DvDw), s1=Nu/Du+Nv/Dv+Nw/Dw,
# p3=NuNvNw/(DuDvDw).
# Multiply through: first term has denominator Du^2 Dv^2 Dw^2, second has
# Du^2 Dv^2 Dw^2 too. So numerator =
# (NuNv Dw+NuNw Dv+NvNw Du - a DuDvDw)^2 -4 (Nu DvDw+Nv DuDw+Nw DuDv)(NuNvNw+b DuDvDw).
# Degrees: first term inside degree 5+5+4=14, square 28? But expected
# pullback degree 10 in each variable. Wait, f3' degree 2 in each
# variable, and X=N/D degree 5/4. The numerator of f3'(X,Y,Z) with common
# denominator Du^2 Dv^2 Dw^2 has first term (NuNv Dw+...)^2 degree 2*(5+5+4)=28 in u? That seems too high; but f3' has terms x^2 y^2 etc., and
# substituting N/D gives degree 2*5=10 in each variable, not 28. The
# common denominator should be Du^2 Dv^2 Dw^2, and the first term
# (NuNv Dw+NuNw Dv+NvNw Du) has degree in u: Nu degree 5, Nv 5, Dw 4 ->
# 14, but the denominator for that term is Du Dv Dw? Let's recalc:
# s2 = NuNv/(DuDv)+NuNw/(DuDw)+NvNw/(DvDw). Common denominator DuDvDw:
# s2=(NuNv Dw+NuNw Dv+NvNw Du)/(DuDvDw). s1=(Nu DvDw+Nv DuDw+Nw DuDv)/(DuDvDw). p3=NuNvNw/(DuDvDw).
# Then f3' numerator over (DuDvDw)^2:
# (s2_num - a D)^2 -4 s1_num (p3_num + b D), where D=DuDvDw.
# Degrees in u: s2_num ~5+5+4=14? NuNv Dw: 5+5+4=14, but s2 should have
# degree 10 in u? Wait NuNv/(DuDv) has degree 5+5=10 in u? Nu is degree
# 5 in u, Nv degree 5 in v, so NuNv Dw has degree 5 in u, 5 in v, 4 in w,
# total 14 but per-variable degree 5,5,4. Good. s2_num degree 5 in u. D
# degree 4 in u. s2_num-aD degree 5 in u. Square degree 10 in u. Second
# term s1_num degree 5 in u, p3_num degree 5 in u, product degree 10. So
# pullback numerator degree 10 in each variable, as expected.
# Compute trivariate polynomial dict over Fp2.
def mul_poly(a,b):
 r={}
 for m,c in a.items():
  for n,d in b.items():
   key=tuple(m[i]+n[i] for i in range(3))
   r[key]=fadd(r.get(key,(0,0)),fmul(c,d))
 return {m:c for m,c in r.items() if c!=(0,0)}
def add_poly(*ps):
 r={}
 for p in ps:
  for m,c in p.items():r[m]=fadd(r.get(m,(0,0)),c)
 return {m:c for m,c in r.items() if c!=(0,0)}
def scale_poly(p,s):return {m:fmul(c,s) for m,c in p.items()}
def pow_poly(p,n):
 r={(0,0,0):(1,0)}
 for _ in range(n):r=mul_poly(r,p)
 return r
# Represent N_u,D_u as polynomials in u with Fp2 coefficients
Nu={(i,0,0):N[i] for i in range(len(N))}
Du={(i,0,0):D[i] for i in range(len(D))}
Nv={(0,i,0):N[i] for i in range(len(N))}
Dv={(0,i,0):D[i] for i in range(len(D))}
Nw={(0,0,i):N[i] for i in range(len(N))}
Dw={(0,0,i):D[i] for i in range(len(D))}
Duv=mul_poly(Du,Dv);Duvw=mul_poly(Duv,Dw)
s2num=add_poly(mul_poly(mul_poly(Nu,Nv),Dw),mul_poly(mul_poly(Nu,Nw),Dv),mul_poly(mul_poly(Nv,Nw),Du))
s1num=add_poly(mul_poly(Nu,mul_poly(Dv,Dw)),mul_poly(Nv,mul_poly(Du,Dw)),mul_poly(Nw,mul_poly(Du,Dv)))
p3num=mul_poly(mul_poly(Nu,Nv),Nw)
term1=add_poly(pow_poly(add_poly(s2num,scale_poly(Duvw,(-a5%P,0))),2))
term2=scale_poly(mul_poly(s1num,add_poly(p3num,scale_poly(Duvw,(b5,0)))),(-4%P,0))
pull=add_poly(term1,term2)
print('pullback terms',len(pull),'maxdeg',[max(m[i] for m in pull) for i in range(3)])
with open('pullback5.pkl','wb') as f:pickle.dump(pull,f)
# Verify pullback vanishes for x-coordinates of P,Q,R with P+Q+R=O.
def ev3(poly,u,v,w):
 val=(0,0)
 for (i,j,k),c in poly.items():val=fadd(val,fmul(c,fmul((pow(u,i,P),0),(pow(v,j,P),0)))) # wrong w
 # do it properly
 val=(0,0)
 for (i,j,k),c in poly.items():
  term=fmul(c,(pow(u,i,P),0));term=fmul(term,(pow(v,j,P),0));term=fmul(term,(pow(w,k,P),0));val=fadd(val,term)
 return val
for k in range(1,10):
 P1=mul(k);Q=mul(k+1);R=mul(k+2)
 # P+Q-R=O, and x(-R)=x(R)
 print(k,ev3(pull,P1[0],Q[0],R[0]))
