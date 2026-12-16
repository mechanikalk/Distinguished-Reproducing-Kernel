from p256lib import *
import random
# We found a bidegree-2 relation between x_k and x_{k+1}. This is the
# x-coordinate translation relation. It may be part of a larger family:
# relations between x_k and x_{k+m} for fixed m. For m=1, bidegree 2.
# For general m, there is a relation of bidegree 2 in x_{k+m} for fixed
# x_k and x_{k+m-1}? Actually, x_{k+m} and x_{k-m} are roots of a
# quadratic in v given u=x_k, because translation by [m]G gives a
# symmetric relation. So for each m, there is a bidegree-2 relation
# between x_k and x_{k+m}, with coefficients depending on m. This is the
# *m-th division relation*. We can fit it and see if the coefficients have
# a pattern that could be extrapolated to large m, potentially giving a
# direct relation for x_{k+m}.
# For m=1, we have the relation. For m=2, x_{k+2} and x_{k-2} are roots of
# a quadratic given x_k. Fit the symmetric biquadratic relation for each m
# and see if the coefficients follow a simple pattern in m.
def fit_relation(m,train,test):
 mons=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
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
for m in range(1,11):
 vec=fit_relation(m,range(1,100),range(100,200))
 print('m',m,'relation',vec is not None)
 if vec:print(vec)
