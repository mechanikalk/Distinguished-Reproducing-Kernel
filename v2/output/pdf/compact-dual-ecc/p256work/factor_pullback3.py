from p256lib import *
import pickle
with open('pullback3.pkl','rb') as f:expr=pickle.load(f)
# The pullback numerator has 330 terms and total degree 16. It should be
# divisible by f3 (degree 4). Let's perform exact polynomial division by f3
# in the ring Fp[u,v,w], using a monomial order. Since f3 has leading term
# u^2 v^2 (coefficient 1) under lex order with u>v>w? Let's use lex order
# and divide.
def f3poly():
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
 def ppow(a,n):
  r={(0,0,0):1}
  for _ in range(n):r=pmul(r,a)
  return r
 def psub(a,b):return padd(a,pscale(b,-1))
 s2={(1,1,0):1,(1,0,1):1,(0,1,1):1}
 s1={(1,0,0):1,(0,1,0):1,(0,0,1):1}
 p3={(1,1,1):1}
 return padd(ppow(psub(s2,{(0,0,0):A}),2),pscale(pmul(s1,padd(p3,{(0,0,0):B})),-4))
f3=f3poly()
# Lex order key (i,j,k) with i primary, then j, then k.
def div_poly(f,g):
 f=dict(f);q={}
 while f:
  mf=max(f);mg=max(g)
  cf=f[mf];cg=g[mg]
  if any(mf[i]<mg[i] for i in range(3)):break
  shift=tuple(mf[i]-mg[i] for i in range(3))
  coeff=cf*inv(cg)%P
  q[shift]=(q.get(shift,0)+coeff)%P
  for m,c in g.items():
   key=tuple(m[i]+shift[i] for i in range(3))
   f[key]=(f.get(key,0)-coeff*c)%P
   if f[key]==0:del f[key]
 return q,f
q,rem=div_poly(expr,f3)
print('quotient terms',len(q),'remainder',rem)
import pickle
with open('pullback3_quotient.pkl','wb') as f:pickle.dump(q,f)
# The quotient should be degree 12 total. It may factor into two degree-6
# polynomials corresponding to the nonzero kernel points. Let's evaluate
# the quotient at random points and try to factor it by treating it as a
# polynomial in w with coefficients in u,v. Or use the fact that it should
# be a product of two polynomials conjugate over Fp2.
print('q sample',list(q.items())[:10])
