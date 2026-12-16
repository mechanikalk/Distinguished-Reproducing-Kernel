from p256lib import *
# Jacobian arithmetic for C2: Y^2=f(x), deg f=5.
f=[12*B,(-36)%P,(-3*B)%P,21,0,(-3)%P]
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
def psub(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P
 return trim(c)
def padd(a,b):
 n=max(len(a),len(b));c=[0]*n
 for i in range(n):c[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(c)
def egcd(a,b):
 if len(b)==1 and b[0]==0:return a,[1],[0]
 old_r,r=a,b;old_s,s=[1],[0];old_t,t=[0],[1]
 while not(len(r)==1 and r[0]==0):
  q,rem=pdiv(old_r,r);old_r,r=r,rem
  old_s,s=s,psub(old_s,pmul(q,s));old_t,t=t,psub(old_t,pmul(q,t))
 lc=old_r[-1]
 return [x*inv(lc)%P for x in old_r],[x*inv(lc)%P for x in old_s],[x*inv(lc)%P for x in old_t]
def reduce_div(a,b):
 while len(a)>3:
  b2=pmul(b,b);num=psub(f,b2);ap=pdiv(num,a)[0]
  lc=ap[-1];ap=[x*inv(lc)%P for x in ap]
  bp=pdiv([(-x)%P for x in b],ap)[1]
  a,b=ap,bp
 return trim(a),trim(b)
def add_div(D1,D2):
 a1,b1=D1;a2,b2=D2
 if len(a1)==1 and a1[0]==1:return D2
 if len(a2)==1 and a2[0]==1:return D1
 d,s,t=egcd(a1,a2)
 b1b2=psub(b2,b1)
 if len(d)==1:
  a=pmul(a1,a2)
  b=padd(b1,pmul(pmul(a1,s),b1b2))
  b=pdiv(b,a)[1]
  return reduce_div(a,b)
 d2,s2,t2=egcd(d,padd(b1,b2))
 a=pdiv(pmul(a1,a2),pmul(d2,d2))[0]
 term1=pmul(pmul(a1,s2),pmul(s,b1b2))
 term2=pmul(pmul(a1,a2),pmul(t2,pdiv(psub(f,pmul(b1,b1)),pmul(d2,d2))[0]))
 b=padd(b1,padd(term1,term2))
 b=pdiv(b,a)[1]
 return reduce_div(a,b)
def mul_div(D,k):
 R=([1],[0])
 while k:
  if k&1:R=add_div(R,D)
  D=add_div(D,D);k//=2
 return R
def Dbar_star(Pt):
 xP,yP=Pt
 a=[(4*B-12*xP)%P,0,3*xP,1]
 Q=[(-8*B)%P,(-12)%P,0,1]
 N=[(144*yP)%P,0,(-72*yP)%P,0,(9*yP)%P]
 d,s,t=egcd(Q,a)
 if len(d)!=1:return None
 Qinv=pdiv(s,a)[1]
 b=pdiv(pmul(N,Qinv),a)[1]
 return reduce_div(a,b)
# Dbar_*: sum of Dbar applied to the points in the divisor. For a
# Mumford divisor <a,b>, the points are roots of a with Y=b(x). The
# sum on E can be computed by a resultant without factoring:
# sum Dbar(x_i,b(x_i)) = (sum x_i', sum y_i') via symmetric functions.
# We can compute the x-coordinates of Dbar points as L(x_i), and the
# y-coordinates as b(x_i)*(x_i^3-12x_i-8b)/(3(4-x_i^2))^2. The sum
# of points on E can be computed by polynomial operations and power
# sums, but it is easier to use the group law via a generic algorithm
# for the sum of points over roots: use the resultant to get the
# polynomial whose roots are the x-coordinates of the sum? The sum of
# points on an elliptic curve has a formula in terms of the
# coefficients of the polynomial through the points. We can compute
# the sum by evaluating at roots in an extension, but for testing
# Dbar_*Dbar^*=[3] we can verify Dbar^*([3]P)=[3]Dbar^*(P) using
# Jacobian arithmetic, which only needs Mumford.
for k in range(1,10):
 D=Dbar_star(mul(k))
 D3=mul_div(D,3)
 Dk3=Dbar_star(mul(3*k))
 print(k,'Dbar*([3]P)=[3]Dbar*(P)',Dk3==D3)
# If Dbar^* is a homomorphism up to [3], then Dbar^*([3]P) should
# equal [3]Dbar^*(P) only if Dbar^* is a group homomorphism, which
# it is not (it's a pullback of divisors, additive on Jac). Actually
# Dbar^*:E->Jac is a morphism with Dbar^*(O)=O, hence a homomorphism
# of abelian varieties, so yes it is additive! Pullback of a degree-3
# map on divisors is additive. So this test should hold.
