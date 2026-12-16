from p256lib import *
# 3-isogeny map
r=R3
t=(6*r*r+2*A)%P
u0=(4*(r**3+A*r+B))%P
# X(x)=Nu(x)/D(x), D=(x-r)^2, Nu=x(x-r)^2+t(x-r)+u0
D=[r*r,-2*r,1]
# Nu=x*(x-r)^2+t*(x-r)+u0
Nu=[0, r*r, (-2*r)%P, 1]
Nu[0]=(Nu[0]-t*r+u0)%P
Nu[1]=(Nu[1]+t)%P
print('Nu',Nu,'D',D)
# Verify map on G
def phi3(Pt):
 if Pt is None:return None
 x,y=Pt
 X=sum(Nu[i]*pow(x,i,P) for i in range(4))%P*inv(sum(D[i]*pow(x,i,P) for i in range(3))%P)%P
 # Y=y X'
 # X'= (Nu' D-Nu D')/D^2
 Np=[i*Nu[i]%P for i in range(1,4)]
 Dp=[i*D[i]%P for i in range(1,3)]
 def ev(poly,x):return sum(c*pow(x,i,P) for i,c in enumerate(poly))%P
 num=0
 # compute Np*D-Nu*Dp
 prod1=[0]*5;prod2=[0]*5
 for i,c in enumerate(Np):
  for j,d in enumerate(D):prod1[i+j]=(prod1[i+j]+c*d)%P
 for i,c in enumerate(Nu):
  for j,d in enumerate(Dp):prod2[i+j]=(prod2[i+j]+c*d)%P
 Ynum=[(prod1[i]-prod2[i])%P for i in range(5)]
 Y=y*ev(Ynum,x)*inv(ev(D,x)**2)%P
 return X,Y
print('phi3(G)',phi3(G))
print('on Eprime',on_curve(phi3(G),AP,BP))
print('additive',all(phi3(add(mul(k),mul(l)))==add(phi3(mul(k)),phi3(mul(l)),AP,BP,P) for k in range(1,5) for l in range(1,5)))
# Bivariate/trivariate polynomial helpers using dict (i,j,k)->coeff
def pmul(a,b):
 r={}
 for (i,j,k),c in a.items():
  for (l,m,n),d in b.items():
   key=(i+l,j+m,k+n);r[key]=(r.get(key,0)+c*d)%P
 return {m:c for m,c in r.items() if c}
def padd(a,b):
 r=dict(a)
 for m,c in b.items():r[m]=(r.get(m,0)+c)%P
 return {m:c for m,c in r.items() if c}
def pscale(a,s):return {m:c*s%P for m,c in a.items()}
def psub(a,b):return padd(a,pscale(b,-1))
def ppow(a,n):
 r={(0,0,0):1}
 for _ in range(n):r=pmul(r,a)
 return r
# f3'(X,Y,Z) with X=Nu(u)/D(u), etc. Numerator:
# (s2-AP)^2 * D(u)^2 D(v)^2 D(w)^2 - 4 s1 (p3+BP) * D(u)^2 D(v)^2 D(w)^2
# where s2=XY+XZ+YZ, s1=X+Y+Z, p3=XYZ.
# To avoid huge polynomials, compute s2n = Nu(u)Nu(v)D(w)+Nu(u)Nu(w)D(v)+Nu(v)Nu(w)D(u)
# over D(u)D(v)D(w), s1n=Nu(u)D(v)D(w)+..., p3n=Nu(u)Nu(v)Nu(w).
# Then f3' numerator = (s2n-AP*Dall)^2 -4 s1n*(p3n+BP*Dall^2? wait s1=s1n/Dall, p3=p3n/Dall^3? Let's be careful.
# Dall=D(u)D(v)D(w). X=Nu(u)/D(u), etc.
# s2 = [Nu(u)Nu(v)D(w)+Nu(u)Nu(w)D(v)+Nu(v)Nu(w)D(u)]/Dall = s2n/Dall.
# s1 = [Nu(u)D(v)D(w)+D(u)Nu(v)D(w)+D(u)D(v)Nu(w)]/Dall = s1n/Dall.
# p3 = Nu(u)Nu(v)Nu(w)/Dall = p3n/Dall.
# f3'=(s2-AP)^2-4 s1(p3+BP)
# = (s2n-AP*Dall)^2/Dall^2 -4 s1n*(p3n+BP*Dall)/Dall^2
# = [(s2n-AP*Dall)^2-4 s1n*(p3n+BP*Dall)]/Dall^2.
# Good.
def Nupoly(var):
 # Nu(x) as a polynomial in one variable
 return {(i,0,0) if var==0 else (0,i,0) if var==1 else (0,0,i):Nu[i] for i in range(4)}
def Dpoly(var):
 return {(i,0,0) if var==0 else (0,i,0) if var==1 else (0,0,i):D[i] for i in range(3)}
Du,Dv,Dw=Dpoly(0),Dpoly(1),Dpoly(2)
NuU,NuV,NuW=Nupoly(0),Nupoly(1),Nupoly(2)
Dall=pmul(pmul(Du,Dv),Dw)
s2n=padd(padd(pmul(pmul(NuU,NuV),Dw),pmul(pmul(NuU,NuW),Dv)),pmul(pmul(NuV,NuW),Du))
s1n=padd(padd(pmul(pmul(NuU,Dv),Dw),pmul(pmul(Du,NuV),Dw)),pmul(pmul(Du,Dv),NuW))
p3n=pmul(pmul(NuU,NuV),NuW)
expr=padd(ppow(psub(s2n,pscale(Dall,AP)),2),pscale(pmul(s1n,padd(p3n,pscale(Dall,BP))),-4))
print('pullback terms',len(expr),'degree',max(sum(m) for m in expr))
# Check if f3 divides expr by evaluating at random points and comparing? We
# can factor by specializing w and using a bivariate factorization, or use
# the known f3 factor. Let's verify expr vanishes for triples with
# P+Q+R=O and for P+Q+R=T (kernel points).
def ev3(poly,u,v,w):
 return sum(c*pow(u,i,P)*pow(v,j,P)*pow(w,k,P) for (i,j,k),c in poly.items())%P
for k in range(1,5):
 P1=mul(k);Q=mul(k+1);R=mul(k+2)
 # P+Q+R=[3k+3]G, not O in general. Use P,Q,-(P+Q) instead.
 R=add(P1,Q);R=(R[0],(-R[1])%P)
 print('triple',k,ev3(expr,P1[0],Q[0],R[0]))
# Save expr
import pickle
with open('pullback3.pkl','wb') as f:pickle.dump(expr,f)
