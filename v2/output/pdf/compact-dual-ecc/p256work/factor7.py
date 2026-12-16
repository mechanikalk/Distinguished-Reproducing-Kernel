from p256lib import P,A,B,inv
from psi7 import psi7

poly=psi7[0]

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

def ppowmod(f,e,m):
 r=[1]
 while e:
  if e&1:r=pdiv(pmul(r,f),m)[1]
  f=pdiv(pmul(f,f),m)[1];e//=2
 return r

def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):
  _,r=pdiv(a,b);a,b=b,r
 z=inv(a[-1]);return [x*z%P for x in a]

# Distinct-degree factorization
f=poly[:]
xp=[0,1]
facs=[]
d=1
while len(f)>1:
 xp=ppowmod(xp,P,f) if d>1 else ppowmod([0,1],P,f)
 g=pgcd(f,xp[:])
 # xp - x
 h=xp[:]
 if len(h)<2:h += [0]*(2-len(h))
 h[1]=(h[1]-1)%P;h=trim(h)
 g=pgcd(f,h)
 if g!=[1]:
  facs.append((d,g))
  f,_=pdiv(f,g)
 d+=1
 if d>len(f):break
print('distinct-degree',[(d,len(g)-1) for d,g in facs], 'remaining',len(f)-1)

# Equal-degree splitting for each factor
import random
random.seed(12345)
def split_equal(g,d):
 if len(g)-1==d:return [g]
 if d==1:
  # linear factors via roots
  roots=[]
  for i in range(len(g)-1):
   pass
  # use random splitting too
  pass
 for _ in range(1000):
  a=[random.randrange(P) for _ in range(len(g)-1)]
  if all(x==0 for x in a):continue
  h=ppowmod(a,(P**d-1)//2,g)
  h[0]=(h[0]-1)%P;h=trim(h)
  h=pgcd(g,h)
  if 1<len(h)-1<len(g)-1:
   q,_=pdiv(g,h)
   return split_equal(h,d)+split_equal(q,d)
 raise RuntimeError('split failed')

allfac=[]
for d,g in facs:
 if len(g)-1==d:
  allfac.append((d,g))
 else:
  for h in split_equal(g,d):allfac.append((d,h))
print('factors',[(d,len(g)-1) for d,g in allfac])
for d,g in allfac:
 print('degree',d,'coeffs',g)
