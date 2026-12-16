from p256lib import *
import random

def xval(k):return mul(k)[0]

def fit(d,train,test):
 mons=[(i,j) for i in range(d+1) for j in range(d+1)]
 cols=len(mons);rows=[]
 for k in train:
  u,v=xval(k),xval(k+1)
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
 if r==cols:return None,None
 free=[c for c in range(cols) if c not in piv]
 vec=[0]*cols
 for c in free:vec[c]=1
 for i,c in enumerate(piv):vec[c]=(-rows[i][free[0]])%P
 for k in test:
  u,v=xval(k),xval(k+1);val=0
  for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
  if val:return None,None
 return vec,mons
pairs=list(range(1,10000))
random.seed(3);random.shuffle(pairs)
vec,mons=fit(2,pairs[:3000],pairs[3000:6000])
print('vec',vec);print('mons',mons)
# verify on fresh 4000 pairs
ok=True
for k in pairs[6000:]:
 u,v=xval(k),xval(k+1);val=0
 for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
 if val:ok=False;break
print('fresh',ok)
