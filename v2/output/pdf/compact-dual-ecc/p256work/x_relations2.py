from p256lib import *
import random
# For each m, fit a general bidegree-d relation between x_k and x_{k+m}.
# The m=1 relation is bidegree 2. For larger m, the relation may have
# higher degree. If the degree grows slowly, it could be useful. If it
# grows like m^2, it's just the division polynomial.
def fit(m,d,train,test):
 mons=[(i,j) for i in range(d+1) for j in range(d+1)]
 cols=len(mons);rows=[]
 for k in train:
  u=mul(k)[0];v=mul(k+m)[0]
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
  u=mul(k)[0];v=mul(k+m)[0];val=0
  for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
  if val:return None
 return vec
for m in range(1,21):
 found=None
 for d in range(1,8):
  vec=fit(m,d,range(1,300),range(300,500))
  if vec:found=d;break
 print('m',m,'min bidegree',found)
