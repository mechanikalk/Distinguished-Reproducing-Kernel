from p256lib import *
def j_inv(a,b):
 return (6912*pow(a,3,P))%P * inv((4*pow(a,3,P)+27*b*b)%P)%P
def quartic(J):
 return [(-J)%P,(512-3*J)%P,(192+3*J)%P,(24-J)%P,1]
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
def roots_for(j):
 J=j*inv(27)%P
 poly=quartic(J)
 xp=ppow([0,1],P,poly)
 g=pgcd(poly,[(xp[i]-(1 if i==1 else 0))%P for i in range(len(xp))])
 roots=[]
 def split(poly):
  if len(poly)==2:
   roots.append((-poly[0]*inv(poly[1]))%P);return
  if len(poly)==1:return
  import random
  for _ in range(50):
   c=random.randrange(P)
   xp=ppow([0,1],(P-1)//2,poly)
   h=pgcd(poly,[(xp[i]-(c if i==0 else 0))%P for i in range(len(xp))])
   if 1<len(h)<len(poly):
    split(h);split(pdiv(poly,h)[0]);return
  roots.append(None)
 split(g)
 return [r for r in roots if r is not None]
for name,a,b in [('E',A,B),("E'",AP,BP)]:
 j=j_inv(a,b);J=j*inv(27)%P
 rs=roots_for(j)
 print(name,'roots',len(rs))
 for Na in rs:
  Nb=J*inv(pow(Na,3,P))%P
  if (Na-1)*(Nb-1)%P==9:
   S=(Na+Nb)%P
   print('Na',Na)
   print('Nb',Nb)
   print('S',S)
   print('S 6th',pow(S,(P-1)//6,P)==1)
   print('S 10th',pow(S,(P-1)//10,P)==1)
