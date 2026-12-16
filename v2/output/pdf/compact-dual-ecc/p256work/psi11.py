from p256lib import P,A,B,inv
from psi7 import psi2,psi3,psi4,psi5,psi6,psi7

def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
def padd(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(r)
def psub(a,b):return padd(a,[(-x)%P for x in b])
def pmul(a,b):
 r=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%P
 return trim(r)
F=[B,A,0,1]
def mulE(u,v):return (padd(pmul(u[0],v[0]),pmul(pmul(u[1],v[1]),F)),padd(pmul(u[0],v[1]),pmul(u[1],v[0])))
def powE(u,n):
 r=([1],[0])
 while n:
  if n&1:r=mulE(r,u)
  u=mulE(u,u);n//=2
 return r
# psi9 = psi6 psi4^3 - psi3 psi5^3
term1=mulE(psi6,powE(psi4,3));term2=mulE(psi3,powE(psi5,3))
psi9=(psub(term1[0],term2[0]),psub(term1[1],term2[1]))
# psi11 = psi7 psi5^3 - psi4 psi6^3
term1=mulE(psi7,powE(psi5,3));term2=mulE(psi4,powE(psi6,3))
psi11=(psub(term1[0],term2[0]),psub(term1[1],term2[1]))
if __name__=='__main__':
 print('psi9 B zero',psi9[1]==[0],'degree',len(psi9[0])-1)
 print('psi11 B zero',psi11[1]==[0],'degree',len(psi11[0])-1)
# find rational roots
def pdiv(a,b):
 a=a[:];q=[0]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
  d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
  trim(a)
 return trim(q),a
def ppowmod(f,e,m):
 r=[1]
 while e:
  if e&1:r=pdiv(pmul(r,f),m)[1]
  f=pdiv(pmul(f,f),m)[1];e//=2
 return r
def pgcd(a,b):
 while not(len(b)==1 and b[0]==0):
  _,r=pdiv(a,b);a,b=b,r
 z=inv(a[-1]);return [x*z%P for x in a]
poly=psi11[0]
xp=ppowmod([0,1],P,poly);sub=xp[:]
if len(sub)<2:sub += [0]*(2-len(sub))
sub[1]=(sub[1]-1)%P;sub=trim(sub)
g=pgcd(poly,sub)
if __name__=='__main__':
 print('rational root gcd degree',len(g)-1,g)
