from p256lib import *
xs={k:mul(k)[0] for k in range(1,10000)}
def find_time_invariant(d,train,test):
 # monomials k^a u^b v^c with a+b+c<=d
 mons=[(a,b,c) for a in range(d+1) for b in range(d+1-a) for c in range(d+1-a-b)]
 cols=len(mons);rows=[]
 # I(k,x_k,x_{k-1}) - I(2,x_2,x_1)=0
 u0=xs[2];v0=xs[1]
 for k in train:
  u=xs[k];v=xs[k-1]
  rows.append([(pow(k,a,P)*pow(u,b,P)*pow(v,c,P)-pow(2,a,P)*pow(u0,b,P)*pow(v0,c,P))%P for a,b,c in mons])
 r=0;piv=[]
 for col in range(cols):
  p=next((i for i in range(r,len(rows)) if rows[i][col]),None)
  if p is None:continue
  rows[r],rows[p]=rows[p],rows[r]
  iv=inv(rows[r][col]);rows[r]=[x*iv%P for x in rows[r]]
  for i in range(len(rows)):
   if i!=r and rows[i][col]:
    f=rows[i][col];rows[i]=[(rows[i][j]-f*rows[r][j])%P for j in range(cols)]
  piv.append(col);r+=1
 if r==cols:return None
 free=[c for c in range(cols) if c not in piv]
 vec=[0]*cols
 for c in free:vec[c]=1
 for i,c in enumerate(piv):vec[c]=(-rows[i][free[0]])%P
 # verify on test
 for k in test:
  u=xs[k];v=xs[k-1]
  val=sum(vec[idx]*pow(k,a,P)*pow(u,b,P)*pow(v,c,P) for idx,(a,b,c) in enumerate(mons))%P
  val0=sum(vec[idx]*pow(2,a,P)*pow(u0,b,P)*pow(v0,c,P) for idx,(a,b,c) in enumerate(mons))%P
  if val!=val0:return None
 return vec,mons
for d in range(1,11):
 res=find_time_invariant(d,range(3,2000),range(2000,4000))
 print('degree',d,'invariant',res is not None)
 if res:
  vec,mons=res;print(vec);print(mons)
