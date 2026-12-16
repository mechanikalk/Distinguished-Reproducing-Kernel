from p256lib import P
# Fp3 arithmetic using the quotient cubic of psi3 as modulus.
# psi3 = 3x^4-18x^2+12bx-9. The rational root R3 is removed. The
# quotient cubic is x^3 + q2 x^2 + q1 x + q0.
from p256lib import R3,B
# Synthetic division of psi3 by (x-R3):
# coefficients ascending: [-9,12B,-18,0,3]
coeff=[-9,12*B,-18,0,3]
q=[0]*4
# Bring down leading coefficient
q[3]=coeff[4]
for i in range(2,-1,-1):
 q[i]=(coeff[i+1]+R3*q[i+1])%P
rem=(coeff[0]+R3*q[0])%P
assert rem==0
# quotient is q[3]x^3+q[2]x^2+q[1]x+q[0]
Q3=[q[0],q[1],q[2],q[3]]
# Make monic
invq=pow(q[3],P-2,P)
MOD=[q[0]*invq%P,q[1]*invq%P,q[2]*invq%P,1]

def add(a,b):return [(a[i]+b[i])%P for i in range(3)]
def sub(a,b):return [(a[i]-b[i])%P for i in range(3)]
def mul(a,b):
 r=[0]*5
 for i in range(3):
  for j in range(3):r[i+j]=(r[i+j]+a[i]*b[j])%P
 # reduce x^3 = -m0 -m1 x -m2 x^2
 for k in range(4,2,-1):
  c=r[k]
  r[k-1]=(r[k-1]-c*MOD[2])%P
  r[k-2]=(r[k-2]-c*MOD[1])%P
  r[k-3]=(r[k-3]-c*MOD[0])%P
 return r[:3]
def pow_(a,e):
 r=[1,0,0]
 while e:
  if e&1:r=mul(r,a)
  a=mul(a,a);e//=2
 return r
def inv_(a):
 # a^(p^2+p) is the norm? In Fp3, a^(p^2+p+1)=Norm(a) in Fp. The
 # inverse is a^(p^2+p)/Norm(a). But we can use extended Euclid or
 # exponentiation: a^(p^3-2) is the inverse.
 return pow_(a,P**3-2)
def frob(a):return pow_(a,P)
def is_fp(a):return a[1]==0 and a[2]==0
