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
# Specialize v,w to random values, get univariate polynomial in u over Fp2.
for _ in range(5):
 v=random.randrange(P);w=random.randrange(P)
 coeff=[(0,0)]*11
 for (i,j,k),c in pull.items():
  coeff[i]=fadd(coeff[i],fmul(c,(pow(v,j,P)*pow(w,k,P)%P,0)))
 coeff=trim(coeff)
 # factor over Fp2: compute gcd(f, x^{p^2}-x) to get product of linear
 # factors, then distinct-degree for higher factors.
 xp=ppowmod([(0,0),(1,0)],P*P,coeff)
 h=xp[:]
 if len(h)<2:h += [(0,0)]*(2-len(h))
 h[1]=fadd(h[1],(-1%P,0));h=trim(h)
 g=pgcd(coeff,h)
 print('linear factor degree',len(g)-1)
 # quotient
 q,_=pdiv(coeff,g)
 print('quotient degree',len(q)-1)
 # Check if quotient has quadratic factors: gcd(q, x^{p^4}-x)
 xp2=ppowmod(xp,P*P,q)
 h2=xp2[:]
 if len(h2)<2:h2 += [(0,0)]*(2-len(h2))
 h2[1]=fadd(h2[1],(-1%P,0));h2=trim(h2)
 g2=pgcd(q,h2)
 print('quadratic factor degree',len(g2)-1)
