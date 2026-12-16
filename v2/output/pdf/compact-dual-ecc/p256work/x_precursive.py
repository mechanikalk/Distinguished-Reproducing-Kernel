from p256lib import *
xs={k:mul(k)[0] for k in range(1,10000)}
def fit_precursive(m,d,train,test):
 # coefficients for P_i(k)=sum_{j=0}^d c_ij k^j, i=0..m
 cols=(m+1)*(d+1)
 rows=[]
 for k in train:
  row=[]
  for i in range(m+1):
   for j in range(d+1):row.append(pow(k,j,P)*xs[k+i]%P)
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
 for k in test:
  val=0;idx=0
  for i in range(m+1):
   for j in range(d+1):val=(val+vec[idx]*pow(k,j,P)*xs[k+i])%P;idx+=1
  if val:return None
 return vec
for m in range(1,7):
 for d in range(0,6):
  vec=fit_precursive(m,d,range(1,2000),range(2000,4000))
  if vec:print('order',m,'degree',d,'relation',vec)
