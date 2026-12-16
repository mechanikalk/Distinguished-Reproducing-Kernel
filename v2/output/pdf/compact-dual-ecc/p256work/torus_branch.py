from p256lib import *
import random

def zroots(Pt):
 x,y=Pt;disc=(x*x-4)%P
 if chi(disc)!=1:return None
 sd=sqrt(disc);z=(x+sd)*inv(2)%P
 return (z,inv(z))
Z={}
for k in range(1,10000):
 z=zroots(mul(k))
 if z is not None:Z[k]=z

# Branch-independent dynamics: F(z_k,z_{k+1})=0 for some choice of roots.
# We can eliminate the branch by using symmetric functions. If z is a root
# of z^2-x_k z+1 and w is a root of w^2-x_{k+1}w+1, then a relation
# F(z,w)=0 for some branches is equivalent to the resultant having a factor.
# Alternatively, use the *norm* N(z,w)=F(z,w)F(z,1/w)F(1/z,w)F(1/z,1/w),
# which is symmetric under branch flips. If F has low degree, N has higher
# degree but can be tested. For a relation of bidegree (1,1), the norm is
# biquadratic. We can directly fit a symmetric polynomial in the elementary
# symmetric functions of the branches: z+1/z=x_k, w+1/w=x_{k+1}, and
# zw+1/(zw), z/w+w/z, etc.
# A general algebraic relation between z_k and z_{k+1} that is independent
# of branches would descend to a relation between x_k and x_{k+1}, which is
# just the group law and is algebraic of degree 2 in x_{k+1} for fixed x_k?
# Actually, given x_k and x_{k+1}, the group law imposes a relation involving
# y_k and y_{k+1}, but eliminating y gives a high-degree relation. So
# branch-independent low-degree dynamics may not exist.
# We can test a simple relation in terms of x_k and x_{k+1}: fit a
# polynomial F(x_k,x_{k+1})=0 of bidegree d. This is branch-independent and
# may reveal a low-degree correspondence.
def xval(k):return mul(k)[0]
for d in range(1,8):
 mons=[(i,j) for i in range(d+1) for j in range(d+1)]
 cols=len(mons)
 rows=[]
 for k in range(1,3000):
  u=xval(k);v=xval(k+1)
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
 if r<cols:
  free=[c for c in range(cols) if c not in piv]
  vec=[0]*cols
  for c in free:vec[c]=1
  for i,c in enumerate(piv):vec[c]=(-rows[i][free[0]])%P
  # verify on k=3000..5000
  ok=True
  for k in range(3000,5000):
   u=xval(k);v=xval(k+1);val=0
   for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
   if val:ok=False;break
  print('x dynamics bidegree',d,ok)
