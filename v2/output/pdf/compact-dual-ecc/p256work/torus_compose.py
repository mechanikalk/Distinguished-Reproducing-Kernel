from p256lib import *
import random

def zval(Pt):
 x,y=Pt;disc=(x*x-4)%P
 if chi(disc)!=1:return None
 sd=sqrt(disc);return (x+sd)*inv(2)%P
Z={}
for k in range(1,5000):
 z=zval(mul(k))
 if z is not None:Z[k]=z

# Fit a symmetric polynomial composition law F(z_a,z_b,z_{a+b})=0 of total
# degree d, using many triples. If a low-degree law exists, the nullspace
# will be nontrivial and the relation will verify on held-out triples.
def fit_composition(d,train,test):
 # monomials in za,zb,zc of total degree <= d
 mons=[]
 for i in range(d+1):
  for j in range(d+1-i):
   for k in range(d+1-i-j):mons.append((i,j,k))
 cols=len(mons)
 rows=[]
 for a,b in train:
  za,zb,zc=Z[a],Z[b],Z[a+b]
  rows.append([pow(za,i,P)*pow(zb,j,P)%P*pow(zc,k,P)%P for i,j,k in mons])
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
 # verify on test
 for a,b in test:
  za,zb,zc=Z[a],Z[b],Z[a+b]
  val=0
  for coeff,(i,j,k) in zip(vec,mons):val=(val+coeff*pow(za,i,P)*pow(zb,j,P)%P*pow(zc,k,P))%P
  if val:return None
 return vec

triples=[(a,b) for a in range(1,300) for b in range(1,300) if a in Z and b in Z and a+b in Z]
random.seed(1);random.shuffle(triples)
for d in range(1,7):
 vec=fit_composition(d,triples[:2000],triples[2000:4000])
 print('degree',d,'composition law',vec is not None)
 if vec:print(vec)
