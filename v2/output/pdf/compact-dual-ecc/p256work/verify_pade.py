from p256lib import *
import subprocess,re
for d in [10,20,50,100,200,500,1000]:
 out=subprocess.check_output(['./pade_relation',str(d)],text=True)
 A={};B={}
 for line in out.splitlines():
  if line.startswith('A '):
   _,i,v=line.split();A[int(i)]=int(v,16)
  elif line.startswith('B '):
   _,i,v=line.split();B[int(i)]=int(v,16)
 ok=True
 for k in range(1,2*d+11):
  x=mul(k)[0]
  av=sum(c*pow(k,i,P) for i,c in A.items())%P
  bv=sum(c*pow(k,i,P) for i,c in B.items())%P
  if (x*av+bv)%P:ok=False;break
 print('d',d,'relation',ok)
