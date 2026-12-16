from p256lib import *
import pickle,random
with open('pullback3_quotient.pkl','rb') as f:Q=pickle.load(f)
# Generate exponent triples (a,b,c) with a+b+c<=4 (degree in each var <=4)
exps=[(a,b,c) for a in range(5) for b in range(5) for c in range(5) if a+b+c<=4]
print('num exps',len(exps))
def evQ(u,v,w):
 val=0
 for (i,j,k),c in Q.items():val=(val+c*pow(u,i,P)*pow(v,j,P)*pow(w,k,P))%P
 return val
def features(u,v,w):
 s1=(u+v+w)%P;s2=(u*v+u*w+v*w)%P;s3=u*v*w%P
 return [pow(s1,a,P)*pow(s2,b,P)%P*pow(s3,c,P)%P for a,b,c in exps]
# Solve linear system
rows=[]
for _ in range(len(exps)+10):
 u=random.randrange(P);v=random.randrange(P);w=random.randrange(P)
 rows.append(features(u,v,w)+[evQ(u,v,w)])
r=0;piv=[]
for c in range(len(exps)):
 p=next((i for i in range(r,len(rows)) if rows[i][c]),None)
 if p is None:continue
 rows[r],rows[p]=rows[p],rows[r]
 iv=inv(rows[r][c]);rows[r]=[x*iv%P for x in rows[r]]
 for i in range(len(rows)):
  if i!=r and rows[i][c]:
   f=rows[i][c];rows[i]=[(rows[i][j]-f*rows[r][j])%P for j in range(len(exps)+1)]
 piv.append(c);r+=1
print('rank',r)
sol=[0]*len(exps)
for i,c in enumerate(piv):sol[c]=rows[i][-1]
for e,c in zip(exps,sol):
 if c:print(e,c)
# Verify
for _ in range(10):
 u=random.randrange(P);v=random.randrange(P);w=random.randrange(P)
 val=sum(c*f for c,f in zip(sol,features(u,v,w)))%P
 assert val==evQ(u,v,w)
print('verified')
