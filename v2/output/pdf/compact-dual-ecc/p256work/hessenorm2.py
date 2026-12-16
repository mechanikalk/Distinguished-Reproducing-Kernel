from p256lib import *
def j_inv(a,b):
 return (6912*pow(a,3,P))%P * inv((4*pow(a,3,P)+27*b*b)%P)%P
def norm_from_j(j):
 J=j*inv(27)%P
 # Solve for S such that the norm pair (Na,Nb) with Na*Nb^3=J and
 # (Na-1)(Nb-1)=9 exists in Fp. We can find Na as a root of the
 # quartic Na(Na+8)^3-J(Na-1)^3=0 and Nb=1+9/(Na-1), then S=Na+Nb.
 # Instead of factoring the quartic, use the relation Nb=J/Na^3 and
 # (Na-1)(Nb-1)=9. Substitute Nb=J/Na^3:
 # (Na-1)(J/Na^3-1)=9 -> (Na-1)(J-Na^3)=9 Na^3
 # -> Na^4 -(J+9)Na^3 + J =0? Let's expand:
 # (Na-1)(J-Na^3)=J Na - Na^4 - J + Na^3
 # = -Na^4+(J+1)Na^3+J Na-J.
 # Set =9 Na^3:
 # -Na^4+(J+1-9)Na^3+J Na-J=0
 # -> Na^4+(8-J)Na^3-J Na+J=0.
 # This is the quartic. Factor it over Fp by finding roots via
 # polynomial gcd with x^p-x. For a root Na, Nb=J/Na^3 and S=Na+Nb.
 def trim(a):
  while len(a)>1 and a[-1]%P==0:a.pop()
  return a
 def pdiv(a,b):
  a=a[:];q=[0]*max(1,len(a)-len(b)+1)
  while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
   d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
   for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
   trim(a)
  return trim(q),a
 def pmul(a,b):
  r=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%P
  return trim(r)
 def ppow(a,e,mod):
  r=[1]
  while e:
   if e&1:r=pdiv(pmul(r,a),mod)[1]
   a=pdiv(pmul(a,a),mod)[1];e//=2
  return r
 def pgcd(a,b):
  while not(len(b)==1 and b[0]==0):a,b=b,pdiv(a,b)[1]
  z=inv(a[-1]);return [x*z%P for x in a]
 # polynomial Na^4+(8-J)Na^3-J Na+J
 poly=[J,(-J)%P,0,(8-J)%P,1]
 xp=ppow([0,1],P,poly)
 g=pgcd(poly,[(xp[i]-(1 if i==1 else 0))%P for i in range(len(xp))])
 # g should be linear or product of linear factors. Find roots by
 # evaluating at all roots if degree small; for our cases g is
 # product of two linears. Use root finding by factoring g.
 roots=[]
 if len(g)==2:
  roots=[(-g[0]*inv(g[1]))%P]
 elif len(g)==3:
  # quadratic: use sqrt
  aa=g[2];bb=g[1];cc=g[0]
  disc=(bb*bb-4*aa*cc)%P
  sd=sqrt(disc)
  roots=[(-bb+sd)*inv(2*aa)%P,(-bb-sd)*inv(2*aa)%P]
 else:
  # product of linears/ quadratics; for now evaluate g at roots of
  # the quartic by trying to split via gcd with x^((p-1)/2)-1 etc.
  # Not needed for the two curves.
  pass
 out=[]
 for Na in roots:
  Nb=J*inv(pow(Na,3,P))%P
  if (Na-1)*(Nb-1)%P==9:
   out.append((Na,Nb,(Na+Nb)%P))
 return out
for name,a,b in [('E',A,B),("E'",AP,BP)]:
 j=j_inv(a,b)
 pairs=norm_from_j(j)
 print(name,'pairs',len(pairs))
 for Na,Nb,S in pairs:
  print('Na',Na)
  print('Nb',Nb)
  print('S',S)
  print('S 6th',pow(S,(P-1)//6,P)==1)
  print('S 10th',pow(S,(P-1)//10,P)==1)
