from p256lib import P,A,B,inv

def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
def padd(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(r)
def psub(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P
 return trim(r)
def pmul(a,b):
 r=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%P
 return trim(r)
def pdiv(a,b):
 a=a[:];q=[0]*max(1,len(a)-len(b)+1)
 while len(a)>=len(b) and not(len(a)==1 and a[0]==0):
  d=a[-1]*inv(b[-1])%P;k=len(a)-len(b);q[k]=d
  for i in range(len(b)):a[i+k]=(a[i+k]-d*b[i])%P
  trim(a)
 return trim(q),a
F=[B,A,0,1]
# A+B*y representation
def mulE(u,v):
 return (padd(pmul(u[0],v[0]),pmul(pmul(u[1],v[1]),F)),padd(pmul(u[0],v[1]),pmul(u[1],v[0])))
def powE(u,n):
 r=([1],[0])
 while n:
  if n&1:r=mulE(r,u)
  u=mulE(u,u);n//=2
 return r
psi2=([0],[2])
psi3=([(-A*A)%P,12*B,6*A,0,3],[0])
inner4=[(-8*B*B-A**3)%P,(-4*A*B)%P,(-5*A*A)%P,20*B,5*A,0,1]
psi4=([0],pmul([4],inner4))
# psi5 = psi4 psi2^3 - psi3^3
psi5=None
def subE(u,v):return (psub(u[0],v[0]),psub(u[1],v[1]))
term1=mulE(psi4,powE(psi2,3));term2=powE(psi3,3)
psi5=subE(term1,term2)
assert psi5[1]==[0]
# psi6: psi6 psi2 = psi3*(psi5 psi2^2 - psi4^2)
# psi5 psi2^2 = psi5 * f (x-poly), psi4^2 = f*inner4^2 (x-poly)
rhs=pmul(psi3[0],psub(psi5[0],pmul([4],pmul(inner4,inner4))))
# P6=2*psi3*(psi5-4*inner4^2)
q=pmul([2],rhs); rem=[0]
assert rem==[0]
psi6=([0],q)
# psi7 = psi5 psi3^3 - psi2 psi4^3 (m=3,n=2? For psi7, use m=3,n=2 in
# psi_{m+n}psi_{m-n}: psi5 psi1 = psi4 psi2 psi2^2 - psi3 psi1 psi3^2 =
# psi4 psi2^3 - psi3^3 is psi5. For psi7, m=4,n=3: psi7 psi1 = psi5 psi3
# psi3^2 - psi4 psi2 psi4^2 = psi5 psi3^3 - psi2 psi4^3.)
term1=mulE(psi5,powE(psi3,3));term2=mulE(psi2,powE(psi4,3))
psi7=subE(term1,term2)
print('psi7 B',psi7[1],'degree',len(psi7[0])-1)
# Find rational roots via gcd x^p-x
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
poly=psi7[0]
xp=ppowmod([0,1],P,poly);sub=xp[:]
if len(sub)<2:sub += [0]*(2-len(sub))
sub[1]=(sub[1]-1)%P;sub=trim(sub)
g=pgcd(poly,sub)
print('gcd degree',len(g)-1,g)
