from p256lib import *
import random

def zval(Pt):
 x,y=Pt;disc=(x*x-4)%P
 if chi(disc)!=1:return None
 sd=sqrt(disc);return (x+sd)*inv(2)%P
Z={}
for k in range(1,20000):
 z=zval(mul(k))
 if z is not None:Z[k]=z

# Fit a polynomial relation F(z_k,z_{k+1})=0 of bidegree d, using many
# consecutive pairs. If the dynamics is algebraic of low degree, the
# nullspace will be nontrivial and verify on held-out pairs.
def fit_dynamics(d,train,test):
 mons=[(i,j) for i in range(d+1) for j in range(d+1)]
 cols=len(mons)
 rows=[]
 for k in train:
  u,v=Z[k],Z[k+1]
  rows.append([pow(u,i,P)*pow(v,j,P)%P for i,j in mons])
 r=0;piv=[]
 for c in range(cols):
  p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
  if p is None:continue
  rows[r],rows[p]=rows[p],rows[r]
  iv=inv(rows[r][c]);rows[r]=[x*iv%P for x in rows[r]]
  for i in range(len(rows)):
   if i!=r and rows[i][c]:
    f=rows[i][c];rows[i]=[(rows[i][j]-f*rows[r][j])%P for j in range(cols)]
  piv.append(c);r+=1
 if r==cols:return None
 free=[c for c in range(cols) if c not in piv]
 vec=[0]*cols
 for c in free:vec[c]=1
 for i,c in enumerate(piv):vec[c]=(-rows[i][free[0]])%P
 for k in test:
  u,v=Z[k],Z[k+1];val=0
  for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
  if val:return None
 return vec
pairs=[k for k in range(1,19000) if k in Z and k+1 in Z]
random.seed(1);random.shuffle(pairs)
for d in range(1,11):
 vec=fit_dynamics(d,pairs[:3000],pairs[3000:6000])
 print('bidegree',d,'relation',vec is not None)
 if vec:print(vec)
