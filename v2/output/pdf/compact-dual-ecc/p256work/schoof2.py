from p256lib import *
# Clean Schoof implementation for short Weierstrass over Fp.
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
def egcd(a,b):
 if len(b)==1 and b[0]==0:return a,[1],[0]
 old_r,r=a,b;old_s,s=[1],[0];old_t,t=[0],[1]
 while not(len(r)==1 and r[0]==0):
  q,rem=pdiv(old_r,r);old_r,r=r,rem
  old_s,s=s,psub(old_s,pmul(q,s));old_t,t=t,psub(old_t,pmul(q,t))
 lc=old_r[-1]
 return [x*inv(lc)%P for x in old_r],[x*inv(lc)%P for x in old_s],[x*inv(lc)%P for x in old_t]
def pinv(a,mod):
 d,s,t=egcd(a,mod)
 if len(d)!=1:return None
 return pdiv(s,mod)[1]
def ppowmod(a,e,mod):
 r=[1]
 while e:
  if e&1:r=pdiv(pmul(r,a),mod)[1]
  a=pdiv(pmul(a,a),mod)[1];e//=2
 return r
# Division polynomials as pairs (A,B) representing A(x)+B(x)y.
def mulpair(u,v,a,b):
 A,B=u;C,D=v
 return (padd(pmul(A,C),pmul(pmul(B,D),[b,a,0,1])),padd(pmul(A,D),pmul(B,C)))
def powpair(u,k,a,b):
 r=([1],[0])
 for _ in range(k):r=mulpair(r,u,a,b)
 return r
def psi_pair(l,a,b):
 if l==0:return ([0],[0])
 if l==1:return ([1],[0])
 if l==2:return ([0],[2])
 if l==3:return ([(-a*a)%P,0,(6*a)%P,0,3],[0])
 if l==4:
  inner=[(-8*b*b-a**3)%P,(-4*a*b)%P,(-5*a*a)%P,(20*b)%P,(5*a)%P,1]
  return ([0],[4*x%P for x in inner])
 if l%2==1:
  m=(l-1)//2
  pm=psi_pair(m,a,b);pm1=psi_pair(m+1,a,b);pm2=psi_pair(m+2,a,b);pmm1=psi_pair(m-1,a,b)
  t1=mulpair(pm2,powpair(pm,3,a,b),a,b)
  t2=mulpair(pmm1,powpair(pm1,3,a,b),a,b)
  return (psub(t1[0],t2[0]),psub(t1[1],t2[1]))
 m=l//2
 pm=psi_pair(m,a,b);pm1=psi_pair(m+1,a,b);pm2=psi_pair(m+2,a,b);pmm1=psi_pair(m-1,a,b);pmm2=psi_pair(m-2,a,b)
 t1=mulpair(pm2,powpair(pmm1,2,a,b),a,b)
 t2=mulpair(pmm2,powpair(pm1,2,a,b),a,b)
 inner=(psub(t1[0],t2[0]),psub(t1[1],t2[1]))
 # divide by 2y: inner should be (0,2*psi_x)
 return ([x*inv(2)%P for x in inner[1]],[0])
class Ring:
 def __init__(self,a,b,mod):
  self.a=a;self.b=b;self.mod=mod
 def reduce(self,A,B):return pdiv(A,self.mod)[1],pdiv(B,self.mod)[1]
 def add(self,P1,Q1):
  if P1 is None:return Q1
  if Q1 is None:return P1
  A1,B1=P1;A2,B2=Q1
  if A1==A2 and B1==B2:
   num=[self.a,0,3];den=[0,2]
   invden=pinv(den,self.mod)
   if invden is None:return 'singular'
   lamA=[0];lamB=pmul(num,invden)
  else:
   den=psub(A2,A1);invden=pinv(den,self.mod)
   if invden is None:return 'singular'
   lamA=pmul(psub(B2,B1),invden);lamB=[0]
  lam2A=padd(pmul(lamA,lamA),pmul(pmul(lamB,lamB),[self.b,self.a,0,1]))
  lam2B=pmul([2],pmul(lamA,lamB))
  x3=psub(psub(lam2A,A1),A2)
  dx=psub(A1,x3)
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
  Ap=ppowmod(A,P,self.mod)
  curve=[self.b,self.a,0,1]
  hp=ppowmod(curve,(P-1)//2,self.mod)
  Bp=pmul(ppowmod(B,P,self.mod),hp)
  return self.reduce(Ap,Bp)
def t_mod_l(l,a,b):
 # Compute t mod l using the Schoof relation:
 # (x^p,y^p)+[p mod l](x,y)=[t mod l](x,y) on E[l].
 psi=psi_pair(l,a,b)
 if psi[1]!=[0]:
  # psi_l should be x-only for odd l; if not, use A+B y? For odd l,
  # B should be 0.
  pass
 mod=psi[0]
 R=Ring(a,b,mod)
 Pt=([0,1],[0,1]) # (x,y)
 F=R.frob(Pt)
 pmod=P%l
 pP=R.mul(pmod,Pt)
 if pP=='singular' or F=='singular':return None
 # Add F + pP
 lhs=R.add(F,pP)
 if lhs=='singular':return None
 # Find t in 0..l-1 with [t]Pt=lhs
 for t in range(l):
  rhs=R.mul(t,Pt)
  if rhs==lhs:return t
 return None
if __name__=='__main__':
 for l in [3,5,7,11,13]:
  print('l',l,'tmod',t_mod_l(l,A,B),'expected',TAU%l)
