from p256lib import P,A,B,G,inv,add,mul
K2=[87024998666328551954333194306738747678431913161632861627507026068197436227917,44874154041996420137019477546372430257441173179712498710239949757158386732538,94823855261478068227267025902372395365167912386168021555169395318244250824783,66623462699530473373641389161987889308883723478093760349898291102264868431024,67365152264111178098972010238208369038004370008719715001604891858417024639168,1]
K8=[109104406684439763144783041604182341777189981339899932932535308674175452624201,51846926160236575967224218283555860374310356421230584898326313149927648798112,103003164831971882113776194224317042293370455532290287839570998633106895664106,57654613711972258379137615000659520226897930185047927041151802591163734614702,21902121224836675602177140281008726464049282191712776125949633560644707209602,1]
E11_2=(90578991976036187271117687029269596261945914214682480958778567988525380596943,37071334664009944921239062352919473870121446511105312869666936897005184676647)
E11_8=(110557359030075035096915896804835625460337865251418199318503177327020621863787,62939391719923311692971021794591752073153223937054961545225006050941459281367)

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
def pscale(a,s):return [x*s%P for x in a]
def pder(a):return [(i*a[i])%P for i in range(1,len(a))]
def peval(a,x):return sum(c*pow(x,i,P) for i,c in enumerate(a))%P

def make_map(K):
 d=len(K)-1
 Kp=pder(K)
 # S_j=N_j/K, with N_0=K', N_1=xK'-dK, N_2=x^2K'-d x K? Wait, derive:
 # S_0=K'/K.
 # S_1=x S_0-d = (xK'-dK)/K.
 # S_2=x^2 S_0-d x-sum x_i = (x^2K'-d x K - (sum x_i)K)/K.
 # S_3=x^3 S_0-d x^2-(sum x_i)x-sum x_i^2.
 # We can compute N_j recursively using power sums and polynomial products.
 # Let e1=sum x_i, e2 etc. For j up to 3, use formulas:
 e1=(-K[-2])%P  # sum roots = -coeff of x^{d-1}
 # sum x_i^2 = e1^2-2e2; e2=coeff of x^{d-2} (sign + for d=5? e2=c_{d-2})
 e2=K[-3]%P
 sum1=e1
 sum2=(e1*e1-2*e2)%P
 # N_j = x^j K' - d x^{j-1} K - sum1 x^{j-2} K - ... - sum_{j-1} K
 # Actually S_j = x^j S_0 - d x^{j-1} - sum1 x^{j-2} - ... - sum_{j-1}
 # So N_j = x^j K' - (d x^{j-1}+sum1 x^{j-2}+...+sum_{j-1})K.
 def xpow(j):return [0]*j+[1]
 def N(j,sums):
  # sums[0..j-1] = sum x_i^0..sum x_i^{j-1}; sum0=d
  poly=pmul(xpow(j),Kp)
  for i in range(j):
   # subtract sums[i] x^{j-1-i} K
   poly=psub(poly,pmul(xpow(j-1-i),pscale(K,sums[i])))
  return poly
 sums=[d,sum1,sum2]
 N0=N(0,sums);N1=N(1,sums);N2=N(2,sums);N3=N(3,sums)
 # T_j=-S_j' = (N_j K' - N_j' K)/K^2? S_j=N_j/K, S_j'=(N_j'K-N_jK')/K^2,
 # so T_j=-S_j'=(N_jK'-N_j'K)/K^2.
 def Tnum(j,Nj):
  return psub(pmul(Nj,Kp),pmul(pder(Nj),K))
 # X = x + (6N2+2aN0)/K + 4(T3+aT1+bT0)/K^2
 # Put over K^2:
 # Xnum = x K^2 + (6N2+2aN0)K + 4(T3+aT1+bT0)
 Xnum=padd(pmul(xpow(1),pmul(K,K)),pmul(padd(pscale(N2,6),pscale(N0,2*A)),K))
 Xnum=padd(Xnum,pscale(padd(padd(Tnum(3,N3),pscale(Tnum(1,N1),A)),pscale(Tnum(0,N0),B)),4))
 Xden=pmul(K,K)
 # Y=y X'(x), X=Xnum/Xden. X'=(Xnum' Xden-Xnum Xden')/Xden^2.
 Ynum=psub(pmul(pder(Xnum),Xden),pmul(Xnum,pder(Xden)))
 Yden=pmul(Xden,Xden)
 return Xnum,Xden,Ynum,Yden

def phi(Pt,K,codomain):
 if Pt is None:return None
 x,y=Pt
 Xnum,Xden,Ynum,Yden=make_map(K)
 xn=peval(Xnum,x);xd=peval(Xden,x)
 yn=peval(Ynum,x);yd=peval(Yden,x)
 return xn*inv(xd)%P,y*yn%P*inv(yd)%P
if __name__=='__main__':
 for name,K,cod in [('K2',K2,E11_2),('K8',K8,E11_8)]:
  a,b=cod
  print(name,'phi(G)',phi(G,K,cod))
  ok=True
  for k in range(1,11):
   for l in range(1,11):
    lhs=phi(add(mul(k),mul(l)),K,cod)
    rhs=add(phi(mul(k),K,cod),phi(mul(l),K,cod),a,b,P)
    if lhs!=rhs:ok=False;print('not additive',k,l);break
   if not ok:break
  print(name,'additive',ok)
  # scalar preservation phi([k]G)=[k]phi(G)
  pg=phi(G,K,cod)
  print(name,'scalar preserved',all(phi(mul(k),K,cod)==mul(k,pg,a,b,P) for k in range(1,20)))
