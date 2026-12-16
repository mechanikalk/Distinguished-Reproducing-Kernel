from p256lib import *
# Schoof's algorithm for short Weierstrass E: y^2=x^3+a x+b over Fp.
# Compute t mod small odd primes l using the ring R=Fp[x,y]/(psi_l,
# y^2-x^3-a x-b), with x formal and y formal. Elements are pairs of
# polynomials (A,B) representing A(x)+B(x)y, with deg A,B < deg psi.
# Multiplication uses y^2=x^3+a x+b.
# Scalar multiplication and addition of points with polynomial coords.
# For l where denominators are invertible mod psi, this works.
def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
def pdiv(a,b):
 a=a[:];q=[0]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
  d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
  trim(a)
 return trim(q),trim(a)
def pmul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%P
 return trim(c)
def padd(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(c)
def psub(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P
 return trim(c)
def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):a,b=b,pdiv(a,b)[1]
 lc=a[-1];return [x*inv(lc)%P for x in a]
def pinvmod(a,mod):
 d,s,t=egcd_poly(a,mod)
 if len(d)!=1:return None
 return pdiv(s,mod)[1]
def egcd_poly(a,b):
 if len(b)==1 and b[0]==0:return a,[1],[0]
 old_r,r=a,b;old_s,s=[1],[0];old_t,t=[0],[1]
 while not(len(r)==1 and r[0]==0):
  q,rem=pdiv(old_r,r);old_r,r=r,rem
  old_s,s=s,psub(old_s,pmul(q,s));old_t,t=t,psub(old_t,pmul(q,t))
 lc=old_r[-1]
 return [x*inv(lc)%P for x in old_r],[x*inv(lc)%P for x in old_s],[x*inv(lc)%P for x in old_t]
class Ring:
 def __init__(self,a,b,mod):
  self.a=a;self.b=b;self.mod=mod;self.deg=len(mod)-1
 def reduce(self,A,B):
  # reduce A+B y: first reduce A,B mod mod, then no y^2 terms
  return pdiv(A,self.mod)[1],pdiv(B,self.mod)[1]
 def add(self,P1,Q1):
  if P1 is None:return Q1
  if Q1 is None:return P1
  A1,B1=P1;A2,B2=Q1
  # slope=(y2-y1)/(x2-x1), x1=x, x2=A2 (polynomial), y1=y, y2=B2
  # For Frobenius test we need to add (x^p,y^p) and [p](x,y), where
  # the first point has polynomial coords. General addition in the
  # quotient ring: lambda=(B2-B1)/(A2-A1) if A2!=A1, else tangent.
  if A1==A2 and B1==B2:
   # doubling: lambda=(3x^2+a)/(2y)
   num=padd([self.a],pmul([0,0,3],[1])) # wrong placeholder
   num=[self.a,0,3]
   den=[0,2] # 2y represented as B=2
   # lambda=num/(2y) -> A=0,B=lambda_y
   invden=pinvmod(den,self.mod)
   if invden is None:return 'singular'
   lamA=[0];lamB=pmul(num,invden)
  else:
   # lambda=(B2-B1)/(A2-A1), with B polynomials and A polynomials
   den=psub(A2,A1)
   invden=pinvmod(den,self.mod)
   if invden is None:return 'singular'
   lamA=pmul(psub(B2,B1),invden);lamB=[0]
  # lambda=lamA+lamB*y. lambda^2 = lamA^2+lamB^2*y^2+2lamA lamB y
  # x3=lambda^2-A1-A2
  lam2A=padd(pmul(lamA,lamA),pmul(pmul(lamB,lamB),[self.b,self.a,1]))
  lam2B=pmul([2],pmul(lamA,lamB))
  x3=psub(psub(lam2A,A1),A2)
  # y3=lambda*(x1-x3)-y1
  dx=psub(A1,x3)
  y3A=padd(pmul(lamA,dx),pmul(pmul(lamB,[self.b,self.a,1]),B1)) # wrong cross?
  # lambda*(A1-x3) - B1*y: (lamA+lamB y)*(dx) - B1 y
  # = lamA*dx + (lamB*dx - B1)*y. No y^2 term.
  y3A=pmul(lamA,dx)
  y3B=psub(pmul(lamB,dx),B1)
  return self.reduce(x3,y3B)
 def mul(self,k,Pt):
  R=None;Q=Pt
  while k:
   if k&1:R=self.add(R,Q)
   Q=self.add(Q,Q);k//=2
  return R
 def frob(self,Pt):
  A,B=Pt
  # x^p mod (psi,curve) = A(x)^p mod psi, y^p=B(x)^p*y^p? Since
  # y is formal, Frobenius on coordinates: (A+B y)^p=A^p+B^p y^p,
  # and y^p=y*(y^2)^((p-1)/2)=y*(x^3+ax+b)^((p-1)/2). For p odd.
  # But in Schoof one uses (x,y)->(x^p,y^p) on the l-torsion, and
  # y^p = y*(x^3+ax+b)^((p-1)/2) mod psi.
  Ap=ppowmod(A,P,self.mod)
  # compute y^p = y * (y^2)^((p-1)/2) = y*(x^3+ax+b)^((p-1)/2)
  curve=[self.b,self.a,0,1]
  hp=ppowmod(curve,(P-1)//2,self.mod)
  Bp=pmul(ppowmod(B,P,self.mod),hp)
  return self.reduce(Ap,Bp)
 def ppowmod(self,a,e):
  r=[1]
  while e:
   if e&1:r=pdiv(pmul(r,a),self.mod)[1]
   a=pdiv(pmul(a,a),self.mod)[1];e//=2
  return r
# Need ppowmod global for frob
ppowmod=Ring.ppowmod
# Division polynomials psi_l for small l, computed by recurrence in
# the polynomial ring over Fp (not quotient). Use standard formulas.
def psi_poly(l,a,b):
 if l==1:return [1]
 if l==2:return [0,2] # 2y, but we work with psi_2/(2y)? For odd l only.
 if l==3:return [0,(-18)%P,0,3] # wrong placeholder
# Use the standard division polynomials for short Weierstrass:
# psi_1=1, psi_2=2y, psi_3=3x^4+6a x^2+12b x-a^2,
# psi_4=4y*(x^6+5a x^4+20b x^3-5a^2 x^2-4ab x-8b^2-a^3)
# Recurrences with y eliminated. For odd l, psi_l is a polynomial in
# x (for l odd). For l=2m+1:
# psi_{2m+1}=psi_{m+2}psi_m^3-psi_{m-1}psi_{m+1}^3 (polynomial in x,y)
# with y^2=curve. For odd indices, psi is x-only. For even indices,
# psi_{2m}= (psi_m/(2y))*(psi_{m+2}psi_{m-1}^2-psi_{m-2}psi_{m+1}^2)
# which is x-only times? psi_{2m} has a factor 2y for even? Actually
# psi_2=2y, psi_4=4y*inner, so even psi have y factor. For odd l,
# the recurrence uses psi_m with m of mixed parity; if m is even,
# psi_m has y, and the product yields y^4 or y^? For l odd, m and
# m+1 have opposite parity; the terms have y^4 and y^4? psi_{m+2}
# psi_m^3: if m even, psi_m has y, psi_m^3 has y^3, psi_{m+2} odd
# x-only -> y^3, not x-only. Wait psi_3 is x-only, psi_5=psi_4
# psi_2^3-psi_1 psi_3^3? Standard recurrence psi_5=psi_4 psi_2^3-
# psi_1 psi_3^3 = (4y inner)*(8y^3)-psi_3^3 = 32 y^4 inner-psi_3^3,
# which is x-only after y^4=(curve)^2. So odd psi is x-only after
# reducing y^2. Implement general division polynomials as pairs
# (A,B) in the ring without quotient, then reduce y^2=curve.
def psi_pair(l,a,b):
 # returns (A,B) representing psi_l as A(x)+B(x)y, using recurrences
 if l==0:return ([0],[0])
 if l==1:return ([1],[0])
 if l==2:return ([0],[2])
 if l==3:
  return ([(-a*a)%P,0,(6*a)%P,0,3],[0])
 if l==4:
  inner=[(-8*b*b-a**3)%P,(-4*a*b)%P,(-5*a*a)%P,(20*b)%P,(5*a)%P,1]
  return ([0], [4*x%P for x in inner])
 # use recurrence psi_{n+1}=psi_n? Better use the standard recurrence
 # psi_{m+n}=psi_{m+1}psi_n? Use duplication/addition formulas:
 # psi_{2m}=psi_m*(psi_{m+1}^2*psi_{m-1}? ) Use the recurrence
 # psi_{2m+1}=psi_{m+2}psi_m^3-psi_{m-1}psi_{m+1}^3
 # psi_{2m}= (psi_m/(2y))*(psi_{m+2}psi_{m-1}^2-psi_{m-2}psi_{m+1}^2)
 # Implement recursively with pairs and exact division by 2y.
 if l%2==1:
  m=(l-1)//2
  p_m=psi_pair(m,a,b);p_m1=psi_pair(m+1,a,b);p_m2=psi_pair(m+2,a,b);p_mm1=psi_pair(m-1,a,b)
  # psi_{m+2} psi_m^3 - psi_{m-1} psi_{m+1}^3
  def mulpair(u,v):
   A,B=u;C,D=v
   # (A+B y)(C+D y)=AC+BD y^2+(AD+BC)y
   return (padd(pmul(A,C),pmul(pmul(B,D),[b,a,0,1])),padd(pmul(A,D),pmul(B,C)))
  def powpair(u,k):
   r=([1],[0])
   for _ in range(k):r=mulpair(r,u)
  return (psub(mulpair(p_m2,powpair(p_m,3))[0],mulpair(p_mm1,powpair(p_m1,3))[0]),
          psub(mulpair(p_m2,powpair(p_m,3))[1],mulpair(p_mm1,powpair(p_m1,3))[1]))
 else:
  m=l//2
  # psi_{2m}=psi_m/(2y)*(psi_{m+2}psi_{m-1}^2-psi_{m-2}psi_{m+1}^2)
  # Compute inner pair, then divide by 2y: if inner has B only? For
  # even l, psi_l should have a y factor, so inner/(2y) is x-only.
  p_m=psi_pair(m,a,b);p_m1=psi_pair(m+1,a,b);p_m2=psi_pair(m+2,a,b);p_mm1=psi_pair(m-1,a,b);p_mm2=psi_pair(m-2,a,b)
  def mulpair(u,v):
   A,B=u;C,D=v
   return (padd(pmul(A,C),pmul(pmul(B,D),[b,a,0,1])),padd(pmul(A,D),pmul(B,C)))
  def powpair(u,k):
   r=([1],[0])
   for _ in range(k):r=mulpair(r,u)
  # psi_{m+2}psi_{m-1}^2 - psi_{m-2}psi_{m+1}^2
  t1=mulpair(p_m2,powpair(p_mm1,2));t2=mulpair(p_mm2,powpair(p_m1,2))
  inner=(psub(t1[0],t2[0]),psub(t1[1],t2[1]))
  # divide by 2y: if inner=(A,B), and psi_m has a y factor when m
  # even, the quotient may be x-only or y? For l even, psi_l should
  # be y*x-only, so inner should be y*x-only, meaning A=0, B=2*psi_x.
  # Return (B/2,0) if A=0.
  if len(inner[0])==1 and inner[0][0]==0:
   return ([x*inv(2)%P for x in inner[1]],[0])
  # otherwise inner may have both; division by y is not polynomial
  # unless A=0. This shouldn't happen for even l.
  return (inner[0],[x*inv(2)%P for x in inner[1]])
# Test psi polynomials for small l
if __name__=='__main__':
 for l in range(1,8):
  pr=psi_pair(l,A,B)
  print(l,pr)
