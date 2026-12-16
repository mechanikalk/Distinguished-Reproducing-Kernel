from p256lib import *
import random
def Xmap(x):return (x+t*inv((x-r)%P)+u*inv((x-r)%P)**2)%P
def Lmap(x):return (x**3+4*B)*inv(3*(4-x*x))%P
r=R3;t=(6*r*r+2*A)%P;u=(4*(r**3+A*r+B))%P
xs=[x for x in range(1,1000) if (x-r)%P and (4-x*x)%P]
def fit(d,train,test):
 mons=[(i,j) for i in range(d+1) for j in range(d+1-i)]
 cols=len(mons);rows=[]
 for x in train:
  L=Lmap(x);X=Xmap(x)
  rows.append([pow(L,i,P)*pow(X,j,P)%P for i,j in mons])
 r=0;piv=[]
 for c in range(cols):
  p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
  if p is None:continue
  rows[r],rows[p]=rows[p],rows[r]
  iv=inv(rows[r][c]);rows[r]=[v*iv%P for v in rows[r]]
  for i in range(len(rows)):
   if i!=r and rows[i][c]:
    f=rows[i][c];rows[i]=[(rows[i][j]-f*rows[r][j])%P for j in range(cols)]
  piv.append(c);r+=1
 if r==cols:return None
 free=[c for c in range(cols) if c not in piv]
 vec=[0]*cols
 for c in free:vec[c]=1
 for i,c in enumerate(piv):vec[c]=(-rows[i][free[0]])%P
 for x in test:
  L=Lmap(x);X=Xmap(x);val=0
  for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(L,i,P)*pow(X,j,P))%P
  if val:return None
 return vec
vec=fit(5,xs[:500],xs[500:])
mons=[(i,j) for i in range(6) for j in range(6-i)]
poly={(i,j):c for (i,j),c in zip(mons,vec) if c}
print('terms',len(poly))
for m,c in sorted(poly.items()):print(m,c)
# Verify the relation at random x values.
for _ in range(100):
 x=random.randrange(P)
 if (x-r)%P and (4-x*x)%P:
  L=Lmap(x);X=Xmap(x);val=0
  for (i,j),c in poly.items():val=(val+c*pow(L,i,P)*pow(X,j,P))%P
  assert val==0
print('verified')
