from p256lib import *
import random
c02=69187469364232031836548821531971153808731075654725806004116076052366752432012
c12=18912966622543345244592276443811745124560244363206818203845469874702288583379
c01=10611823652473893274313545447190838050033789676985271560189827737469460352601
c11=93209239692248433852297250834872839442710135521129016382835110513000690843884
# Search for a polynomial invariant I(u,v) of bidegree d such that
# I(x_k,x_{k-1}) is constant. Equivalently, I(x_{k+1},x_k)-I(x_k,x_{k-1})=0.
# Fit coefficients using many k, then verify constancy on held-out k.
xs={k:mul(k)[0] for k in range(1,5000)}
def find_invariant(d,train,test):
 mons=[(i,j) for i in range(d+1) for j in range(d+1)]
 cols=len(mons);rows=[]
 for k in train:
  u=xs[k];v=xs[k-1];w=xs[k+1]
  # I(u,v)-I(w,u)
  row=[]
  for i,j in mons:
   row.append((pow(u,i,P)*pow(v,j,P)-pow(w,i,P)*pow(u,j,P))%P)
  rows.append(row)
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
 # verify invariant on test
 vals=set()
 for k in test:
  u=xs[k];v=xs[k-1];val=0
  for coeff,(i,j) in zip(vec,mons):val=(val+coeff*pow(u,i,P)*pow(v,j,P))%P
  vals.add(val)
 if len(vals)==1:return vec,mons,vals
 return None
for d in range(1,8):
 res=find_invariant(d,range(2,1000),range(1000,2000))
 print('degree',d,'invariant',res is not None)
 if res:
  vec,mons,vals=res;print('vec',vec);print('mons',mons);print('vals',vals)
