from p256lib import *
import random,time

def zroots(Pt):
 x,y=Pt;disc=(x*x-4)%P
 if chi(disc)!=1:return None
 sd=sqrt(disc);z=(x+sd)*inv(2)%P
 return (z,inv(z))

def zval(Pt):
 r=zroots(Pt)
 return r[0] if r else None

# Test multiplicative relation z_{a+b}=z_a z_b for many pairs, using the
# same branch convention (sqrt root). Also test quotient and additive.
Ntest=2000
Z={}
for k in range(1,Ntest+1):
 z=zval(mul(k))
 if z is not None:Z[k]=z
print('defined',len(Z),'of',Ntest)
mult_bad=0;mult_good=0
for a in range(1,500):
 for b in range(1,500):
  if a in Z and b in Z and a+b in Z:
   if Z[a+b]==Z[a]*Z[b]%P:mult_good+=1
   else:mult_bad+=1
print('multiplicative good',mult_good,'bad',mult_bad)
# Test z_{a+b}=z_a*z_b/z_1
z1=Z[1]
bad=good=0
for a in range(1,500):
 for b in range(1,500):
  if a in Z and b in Z and a+b in Z:
   if Z[a+b]==Z[a]*Z[b]%P*inv(z1)%P:good+=1
   else:bad+=1
print('normalized multiplicative good',good,'bad',bad)
# Test z_{a+b}=z_a+z_b (additive)
bad=good=0
for a in range(1,500):
 for b in range(1,500):
  if a in Z and b in Z and a+b in Z:
   if Z[a+b]==(Z[a]+Z[b])%P:good+=1
   else:bad+=1
print('additive good',good,'bad',bad)
