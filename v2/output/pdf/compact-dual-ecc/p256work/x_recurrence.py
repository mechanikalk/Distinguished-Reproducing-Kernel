from p256lib import *
# Compute x_k for k=1..3000
xs=[None]+[mul(k)[0] for k in range(1,3001)]

def find_recurrence(m,train,test):
 # x_{k+m}=c0 x_k+...+c_{m-1}x_{k+m-1}+d
 rows=[]
 for k in train:
  rows.append([xs[k+i] for i in range(m)]+[1,xs[k+m]])
 ncols=m+1;r=0;piv=[]
 for c in range(ncols):
  p=next((i for i in range(r,len(rows)) if rows[i][c]%P),None)
  if p is None:continue
  rows[r],rows[p]=rows[p],rows[r]
  iv=inv(rows[r][c]);rows[r]=[v*iv%P for v in rows[r]]
  for i in range(len(rows)):
   if i!=r and rows[i][c]%P:
    f=rows[i][c];rows[i]=[(rows[i][j]-f*rows[r][j])%P for j in range(ncols+1)]
  piv.append(c);r+=1
 if r<ncols:return None
 coeff=[0]*ncols
 for i,c in enumerate(piv):coeff[c]=rows[i][-1]%P
 for k in test:
  val=(sum(coeff[i]*xs[k+i] for i in range(m))+coeff[m])%P
  if val!=xs[k+m]:return None
 return coeff
for m in range(1,101):
 coeff=find_recurrence(m,range(1,2*m+2),range(2*m+2,500))
 if coeff:print('order',m,'recurrence',coeff)
