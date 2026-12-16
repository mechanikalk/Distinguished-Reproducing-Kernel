from p256lib import *
c00=10236718136439997894548900903186337911614279579405980157695164501729742354822
c01=10611823652473893274313545447190838050033789676985271560189827737469460352601
c02=69187469364232031836548821531971153808731075654725806004116076052366752432012
c11=93209239692248433852297250834872839442710135521129016382835110513000690843884
c12=18912966622543345244592276443811745124560244363206818203845469874702288583379
c22=1
# relation: c00+c01(u+v)+c02(u^2+v^2)+c11 uv+c12 uv(u+v)+c22 u^2v^2=0
def rel(u,v):
 return (c00+c01*(u+v)+c02*(u*u+v*v)+c11*u*v+c12*u*v*(u+v)+u*u*v*v)%P
# Verify for k=1..20000
for k in range(1,20000):
 u=mul(k)[0];v=mul(k+1)[0]
 if rel(u,v):print('fail',k);break
else:print('all 19999 relations hold')
# Check symmetry and roots: for u=x_k, the two roots in v are x_{k+1} and
# x_{k-1}. Verify by evaluating the quadratic.
def roots_for_u(u):
 # A v^2+B v+C
 A=(c02+c12*u+u*u)%P
 B=(c01+c11*u+c12*u*u)%P
 C=(c00+c01*u+c02*u*u)%P
 disc=(B*B-4*A*C)%P
 if chi(disc)!=1:return []
 sd=sqrt(disc)
 return [(-B+sd)*inv(2*A)%P,(-B-sd)*inv(2*A)%P]
for k in range(2,20):
 u=mul(k)[0]
 roots=roots_for_u(u)
 expected=[mul(k+1)[0],mul(k-1)[0]]
 print(k,roots==expected or set(roots)==set(expected))
