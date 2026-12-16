from p256lib import *
# C2: u^2 = (x^3-3x+b)/(3(4-x^2)), or model Y^2=f(x)=3(4-x^2)(x^3-3x+b)
# with Y=3(4-x^2)u. Dbar(x,u)=(L(x), u*(x^3-12x-8b)/(3(4-x^2))).
# In (x,Y): y_D=Y*(x^3-12x-8b)/(3(4-x^2))^2.
def L(x):return (pow(x,3,P)+4*B)*inv(3*(4-x*x))%P
def yD_from_xY(x,Y):
 return Y*(pow(x,3,P)-12*x-8*B)%P*inv(pow(3*(4-x*x),2,P))%P
# Verify Dbar maps C2 to E for random x,Y on C2.
import random
for _ in range(100):
 x=random.randrange(P)
 fx=3*(4-x*x)%P*(pow(x,3,P)-3*x+B)%P
 if chi(fx)!=1:continue
 Y=sqrt(fx)
 yD=yD_from_xY(x,Y)
 assert (yD*yD-pow(L(x),3,P)-A*L(x)-B)%P==0
print('Dbar maps C2 to E')
# C2 has a degree-3 map to E. For a genus-2 curve with a degree-3
# elliptic subcover, Jac(C2) is (3,3)-isogenous to E x E_comp. Find
# E_comp by the complementary degree-3 map. A genus-2 curve with a
# degree-3 map to E has a model y^2 = quartic? Use the fact that
# C2 is bielliptic: it has involutions. The complementary curve can
# be found via the (3,3)-isogeny kernel: the kernel of Dbar^*:E->Jac
# is a subgroup of E[3] if Dbar_* Dbar^*=[3]. If the kernel is a
# rational 3-torsion subgroup, then E_comp=E/K. Compute Dbar^* on
# E and Dbar_* back using the Jacobian of C2 (Cantor arithmetic).
# Alternatively, find E_comp from the 3-division points: Dbar^*(P)
# for P in E[3] should be related to the other elliptic subcover.
# Implement Jacobian of C2 via Mumford representation and add.
# C2: y^2=f(x), deg f=5. Mumford: divisor <a(x),b(x)> with a monic
# deg2, b deg<2, a | f-b^2. Add using Cantor's algorithm.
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
def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):a,b=b,pdiv(a,b)[1]
 return [x*inv(a[-1])%P for x in a]
def pdeg(a):return len(a)-1
# f(x)=3(4-x^2)(x^3-3x+b)
f=[12*B,(-36)%P,(-3*B)%P,21,0,(-3)%P]
# Cantor reduction for deg f=5, genus2.
def reduce_div(a,b):
 # reduce <a,b> to deg a<=2
 while pdeg(a)>2:
  # a' = (f-b^2)/a, b'=(-b) mod a'
  b2=pmul(b,b)
  num=psub(f,b2)
  ap=pdiv(num,a)[0]
  # make monic
  lc=ap[-1];ap=[x*inv(lc)%P for x in ap]
  bp=pdiv([(-x)%P for x in b],ap)[1]
  a,b=ap,bp
 return trim(a),trim(b)
def add_div(D1,D2):
 a1,b1=D1;a2,b2=D2
 if D1==( [1],[0]):return D2
 if D2==( [1],[0]):return D1
 d,s,t=extended_gcd(a1,a2)
 # d=s*a1+t*a2
 # if d=1: a=a1*a2, b=b1+a1*s*(b2-b1) mod a
 if pdeg(d)==0:
  a=pmul(a1,a2)
  b=padd(b1,pmul(pmul(a1,s),psub(b2,b1)))
  b=pdiv(b,a)[1]
  return reduce_div(a,b)
 # general Cantor
 d2,s2,t2=extended_gcd(d,padd(b1,b2))
 # d2=s2*d+t2*(b1+b2)
 a=pmul(pmul(a1,a2),inv(pow(d2[-1],2,P)))
 # b = b1 + a1*s2*s*(b2-b1) + a1*a2*t2*(f-b1^2)/d2^2? use standard
 # simplify by using the fact we only need Dbar^* on points; use
 # direct divisor addition via functions instead.
 return None
def extended_gcd(a,b):
 if len(b)==1 and b[0]==0:return a,[1],[0]
 old_r,r=a,b;old_s,s=[1],[0];old_t,t=[0],[1]
 while not(len(r)==1 and r[0]==0):
  q,rem=pdiv(old_r,r)
  old_r,r=r,rem
  old_s,s=s,psub(old_s,pmul(q,s))
  old_t,t=t,psub(old_t,pmul(q,t))
 lc=old_r[-1]
 return [x*inv(lc)%P for x in old_r],[x*inv(lc)%P for x in old_s],[x*inv(lc)%P for x in old_t]
# For Dbar^*: E->Jac(C2), take a point P=(xP,yP) on E. The pullback
# divisor on C2 is the sum of the 3 points (x_i,u_i) over x_i roots
# of L(x)=xP, with u_i determined by yP. This is a degree-3 divisor.
# Dbar_*: Jac(C2)->E sums the images of the points. Then
# Dbar_* Dbar^*(P) = sum over i Dbar(x_i,u_i) = 3P if the three
# points are the full fiber and Dbar is degree3. So Dbar^* followed
# by Dbar_* is [3]. The complementary curve is the Prym of the
# degree-3 cover, and its 3-torsion can be computed from the kernel
# of Dbar_* on Jac(C2)[3]. We can find E_comp as the quotient of
# Jac(C2) by the image of E[3] under Dbar^*. If Dbar^* is injective
# on E[3], the quotient is E_comp. But Dbar^* may have a kernel.
# A simpler route: the complementary degree-3 map exists by Kuhn.
# Its codomain can be computed from the 3-division polynomial of the
# genus-2 curve via the Richelot/ (3,3)-isogeny. We can derive it
# using the fact that C2 is a *bielliptic* genus-2 curve with an
# involution, and Dbar is one of the maps. The complementary map may
# be Dbar composed with the hyperelliptic involution or another
# involution. If Dbar' = Dbar ∘ iota for an involution iota of C2,
# then E_comp=E. Does C2 have an involution making Dbar∘iota another
# degree3 map? C2 has the hyperelliptic involution (x,Y)->(x,-Y),
# which makes yD -> -yD, so Dbar∘hyperelliptic = [-1]∘Dbar, same E.
# Other involutions: x->-x? f(-x)=3(4-x^2)((-x)^3+3x+b) =
# 3(4-x^2)(-x^3+3x+b), not ±f. There may be an involution from the
# bielliptic structure: C2: Y^2=3(4-x^2)(x^3-3x+b) has a degree-2
# map to E given by (x,Y)->(x,Y/(3(4-x^2)))? That's the original
# quotient. Another involution comes from the (2,2,2) structure.
# If C2 has a second degree-2 map to an elliptic curve E2, then
# Jac(C2)~E x E2, and Dbar gives a degree-3 map E->? Actually the
# degree-3 map Dbar:C2->E composed with the degree-2 quotient
# C2->E2 gives a degree-6 map E2->E, so E2 is 6-isogenous to E.
# E_comp could be the 2-isogenous curve, but E has no rational 2-isogeny.
# Wait, C2 is genus2 with a degree-2 map to E (the original quotient)
# and a degree-3 map to E. Then Jac(C2) has E as an isogeny factor
# with multiplicity? A genus2 Jacobian can have E twice if C2->E is
# degree2 and another degree3? The (3,3)-isogeny gives E x E_comp,
# and the degree-2 quotient gives E, so E_comp is 2-isogenous to E?
# But E has no rational 2-isogeny, so E_comp=E! Let's verify the
# logic: C2 -> E is degree2 (quotient by hyperelliptic involution in
# the u model? The original C2: u^2=(x^3-3x+b)/(3(4-x^2)) has a
# degree-2 map to E: (x,u)->(x,u*sqrt(3(4-x^2))) requiring s, so not
# rational. In the Y model, the map (x,Y)->(x,Y/(3(4-x^2))) also
# requires division by 3(4-x^2), which is rational! y=Y/(3(4-x^2)).
# Then y^2=Y^2/(3(4-x^2))^2=(x^3-3x+b)/(3(4-x^2)), not E. So it's
# not E. The map C2->E from the original C3 quotient is (x,u)->(x,
# u*s) with s=sqrt(3(4-x^2)), not rational on C2. In the Y model,
# s=Y/u? Hmm C2 was defined as u^2=(x^3-3x+b)/(3(4-x^2)), and the
# map to E is (x,u)->(x,u*sqrt(3(4-x^2))), not rational. So C2 does
# not have a rational degree-2 map to E; the original quotient was
# C3->E, and C3->C2 is degree2. C2 is a separate genus2 curve.
# The degree-3 map Dbar:C2->E is real. The complementary curve is
# nontrivial.
# Find E_comp via the (3,3)-isogeny: for a genus2 curve with a
# degree3 map to E, the other elliptic subcover can be computed by
# finding a second degree3 map. There is a classical formula: if
# C2: y^2=f(x) with a degree3 map to E, then E_comp is given by the
# cubic resolvent of the 3-division. We can compute it using the
# Jacobian 3-torsion and the action of Frobenius. The zeta function
# of C2 determines the product #E * #E_comp. If we can get #Jac(C2)
# by point counting over Fp and a few extensions, and #E is known,
# then #E_comp = #Jac/#E. Point counting Jac(C2) over Fp can be done
# by counting affine points and using the fact that for a genus2
# curve, #Jac(Fp)=p^2+1+2? Actually #Jac(Fp)=sum_{i=0}^4 alpha_i
# where alpha_i are Frobenius eigenvalues; #C(Fp)=p+1-(alpha+beta),
# #C(Fp2)=p^2+1-(alpha^2+beta^2+2 gamma?) For genus2, #Jac(Fp)=
# p^2+1 + 2a? Let's recall: #C(Fp)=p+1-t1, #Jac(Fp)=p^2+1-t1*p+t2
# where t1=sum alpha_i, t2=sum_{i<j}alpha_i alpha_j. We can get t1
# from #C(Fp), and t2 from #C(Fp2): #C(Fp2)=p^2+1-(t1^2-2t2+2p)
# => t2=(t1^2+2p - (p^2+1-#C(Fp2)))/2? Then #Jac(Fp)=p^2+1-t1*p+t2.
# But we need #C(Fp2), which requires Fp2 point counting, doable.
# Then #E_comp=#Jac/#E if the isogeny is E x E_comp and #Jac=#E*#Ecomp.
# However #Jac may be divisible by #E; compute it.
print('Dbar verified; point counting next')
