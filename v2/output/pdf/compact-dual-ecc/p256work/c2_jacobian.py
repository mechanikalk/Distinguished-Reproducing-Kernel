import sys
sys.path.insert(0,'p256work')
from p256lib import P,B,A,N,G,mul,add,inv,sqrt
# Fp2 = Fp[i], i^2=-1
def f2(a): return (a%P,0)
def add2(u,v): return ((u[0]+v[0])%P,(u[1]+v[1])%P)
def sub2(u,v): return ((u[0]-v[0])%P,(u[1]-v[1])%P)
def mul2(u,v): return ((u[0]*v[0]-u[1]*v[1])%P,(u[0]*v[1]+u[1]*v[0])%P)
def inv2(u):
    d=(u[0]*u[0]+u[1]*u[1])%P; di=inv(d); return (u[0]*di%P,(-u[1])*di%P)
def div2(u,v): return mul2(u,inv2(v))
def pow2(u,e):
    r=(1,0)
    while e:
        if e&1:r=mul2(r,u)
        u=mul2(u,u);e//=2
    return r
def neg2(u): return ((-u[0])%P,(-u[1])%P)
Z=(0,0); O=(1,0)
# polynomials over Fp2, ascending
def ptrim(a):
    a=a[:]
    while len(a)>1 and a[-1]==Z:a.pop()
    return a
def pdeg(a): return -1 if a==[Z] else len(a)-1
def pmonic(a):
    lc=a[-1]
    if lc==Z: raise ZeroDivisionError
    il=inv2(lc)
    return [mul2(c,il) for c in a]
def pdivmod(a,b):
    a=a[:]; db=pdeg(b); lc=inv2(b[-1]); q=[Z]*max(1,len(a)-db)
    while pdeg(a)>=db and not (len(a)==1 and a[0]==Z):
        d=pdeg(a)-db; c=mul2(a[-1],lc); q[d]=c
        for i in range(db+1): a[i+d]=sub2(a[i+d],mul2(c,b[i]))
        a=ptrim(a)
    return ptrim(q),a
def pmod(a,b): return pdivmod(a,b)[1]
def pmul(a,b):
    r=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=add2(r[i+j],mul2(x,y))
    return ptrim(r)
def psub(a,b):
    n=max(len(a),len(b));r=[Z]*n
    for i in range(n):
        x=a[i] if i<len(a) else Z;y=b[i] if i<len(b) else Z
        r[i]=sub2(x,y)
    return ptrim(r)
def padd(a,b):
    n=max(len(a),len(b));r=[Z]*n
    for i in range(n):
        x=a[i] if i<len(a) else Z;y=b[i] if i<len(b) else Z
        r[i]=add2(x,y)
    return ptrim(r)
def pxgcd(a,b):
    if b==[Z]: return pmonic(a),[inv2(a[-1])],[Z]
    old_r,r=a,b; old_s,s=[O],[Z]; old_t,t=[Z],[O]
    while r!=[Z]:
        q,rem=pdivmod(old_r,r)
        old_r,r=r,rem
        old_s,s=s,psub(old_s,pmul(q,s))
        old_t,t=t,psub(old_t,pmul(q,t))
    lc=old_r[-1]; il=inv2(lc)
    return [mul2(c,il) for c in old_r],[mul2(c,il) for c in old_s],[mul2(c,il) for c in old_t]
def pgcd(a,b):
    while b!=[Z]:
        a,b=b,pmod(a,b)
    return pmonic(a)
# F = (12-3x^2)(x^3-3x+b)
Fx=pmul([(12)%P,(0)],[Z]) if False else None
# C2: Y^2 = 3(4-x^2)(x^3-3x+b), with Y=3(4-x^2)u.
F=pmul([f2(3*B),f2(-9),Z,f2(3)],[f2(4),Z,f2(-1)])
def mumford_point(x,y):
    return [sub2(Z,x),O],[y]
def mumford_ok(D):
    a,b=D
    return pdeg(a)<=2 and pdeg(b)<pdeg(a) and pmod(psub(pmul(b,b),F),a)==[Z]
def compose(D1,D2):
    a1,b1=D1;a2,b2=D2
    d1,s1,s2=pxgcd(a1,a2)
    d,s,t=pxgcd(d1,padd(b1,b2))
    a=pdivmod(pmul(a1,a2),pmul(d,d))[0]
    b0=padd(pmul(pmul(s1,a1),b2),pmul(pmul(s2,a2),b1))
    num=padd(pmul(s,b0),pmul(t,padd(pmul(b1,b2),F)))
    b=pdivmod(num,d)[0]
    b=pmod(b,a)
    return (a,b)
def reduce(D):
    a,b=D
    while pdeg(a)>2:
        num=psub(F,pmul(b,b))
        a=pdivmod(num,a)[0]
        a=pmonic(a)
        b=pmod([neg2(c) for c in b],a)
    return (a,b)
def jac_add(D1,D2):
    return reduce(compose(D1,D2))
def jac_neg(D):
    a,b=D
    return (a,[neg2(c) for c in b])
def jac_mul(D,n):
    R=([O],[Z])
    while n:
        if n&1:R=jac_add(R,D)
        D=jac_add(D,D);n//=2
    return R
# D-map and fiber
def L(x): return div2(add2(pow2(x,3),f2(4*B)),mul2(f2(3),sub2(f2(4),mul2(x,x))))
def Lp(x):
    # L'(x) = -3(x^3-12x-8b)/(3(4-x^2))^2
    num=sub2(sub2(pow2(x,3),mul2(f2(12),x)),f2(8*B))
    den=mul2(f2(3),sub2(f2(4),mul2(x,x)))
    return div2(mul2(f2(-3),num),mul2(den,den))
def Dmap(Pt):
    # C2 model: Y^2=3(4-x^2)(x^3-3x+b).  A point (x,y) of E lifts to
    # Y=y*s with s^2=3(4-x^2), and Dbar(x,Y)=(L(x),Y*(x^3-12x-8b)/(3(4-x^2))^2).
    x=f2(Pt[0]);y=f2(Pt[1])
    s2=mul2(f2(3),sub2(f2(4),mul2(x,x)))
    s=sqrt2(s2)
    Y=mul2(y,s)
    xd=L(x)
    num=sub2(sub2(pow2(x,3),mul2(f2(12),x)),f2(8*B))
    den=mul2(f2(3),sub2(f2(4),mul2(x,x)))
    yd=div2(mul2(Y,num),mul2(den,den))
    return (xd,yd)
def sqrt2(a):
    if a[1]==0:
        r=sqrt(a[0])
        if r is not None:return (r,0)
        # -1 is nonsquare mod p, so if a is nonsquare then -a is square.
        return (0,sqrt((-a[0])%P))
    # Tonelli-Shanks for Fp2, p^2 % 4 = 1
    if pow2(a,(P*P-1)//2)==((-1)%P,0):return None
    q=P*P-1;s=0
    while q%2==0:s+=1;q//=2
    import random
    while True:
        z=(random.randrange(P),random.randrange(P))
        if pow2(z,(P*P-1)//2)==((-1)%P,0):break
    c=pow2(z,q);x=pow2(a,(q+1)//2);t=pow2(a,q);m=s
    while t!=O:
        i=1;t2=mul2(t,t)
        while t2!=O:t2=mul2(t2,t2);i+=1
        b=c
        for _ in range(m-i-1):b=mul2(b,b)
        x=mul2(x,b);t=mul2(t,mul2(b,b));c=mul2(b,b);m=i
    return x
def fiber_divisor(Pt):
    # D(Q) = (u,v); fiber points are Q and its two horizontal partners.
    x=f2(Pt[0]);y=f2(Pt[1])
    xd,yd=Dmap(Pt)
    s2=mul2(f2(3),sub2(f2(4),mul2(x,x)))
    s=sqrt2(s2)
    # The E D-map fiber cubic is X^3+3*xd*X^2+4b-12*xd=0.  It has the
    # target abscissa x as a root; divide it out to get the other two roots.
    q2=add2(mul2(f2(3),xd),x)
    q1=mul2(x,q2)
    q0=add2(sub2(f2(4*B),mul2(f2(12),xd)),mul2(x,q1))
    assert q0==Z, q0
    # Quadratic X^2+q2 X+q1=0.
    disc=sub2(mul2(q2,q2),mul2(f2(4),q1))
    sd=sqrt2(disc)
    roots=[x, div2(sub2(neg2(q2),sd),f2(2)), div2(add2(neg2(q2),sd),f2(2))]
    pts=[]
    for r in roots:
        fcrit=sub2(sub2(pow2(r,3),mul2(f2(12),r)),f2(8*B))
        sr2=mul2(f2(3),sub2(f2(4),mul2(r,r)))
        # bar D(x,u)=(L(x), u*fcrit/(3(4-x^2))) on C2, so
        # u_r = 3*yd*(4-r^2)/fcrit(r).  The hyperelliptic ordinate is
        # Y_r=u_r*s_r^2 with s_r^2=3(4-r^2).
        ur=div2(mul2(f2(3),mul2(yd,sub2(f2(4),mul2(r,r)))),fcrit)
        # E D-map fiber ordinate: y_r=yd*s_r^3/fcrit.  The C2
        # hyperelliptic ordinate is Y_r=y_r*s_r.
        sr=sqrt2(sr2)
        yr=div2(mul2(yd,pow2(sr,3)),fcrit)
        Yr=mul2(yr,sr)
        pts.append((r,Yr))
    return pts
if __name__=='__main__':
    # sanity: F deg 5
    print('F',F)
    # test Mumford for a random point: find x with F(x) square in Fp2 (always? not always)
    # test fiber sum for small k
    for k in range(1,11):
        Pt=mul(k)
        try:
            pts=fiber_divisor(Pt)
            D=([O],[Z])
            for x,y in pts:
                D=jac_add(D,mumford_point(x,y))
            print(k,'fiber sum',D,'ok',mumford_ok(D))
        except Exception as e:
            print(k,'error',type(e).__name__,e)


# Monic model for Cantor arithmetic: F has leading coefficient -3.  Choose
# s^2=-3 in Fp2 and set f_monic=F/(-3), Y=y/s.
lc=F[-1]
s_lc=sqrt2(lc)
f_monic=[mul2(c,inv2(lc)) for c in F]
def to_monic(D):
    a,b=D
    return (a,[mul2(c,inv2(s_lc)) for c in b])
def from_monic(D):
    a,b=D
    return (a,[mul2(c,s_lc) for c in b])
def mumford_ok_monic(D):
    a,b=D
    return pdeg(a)<=2 and pdeg(b)<pdeg(a) and pmod(psub(pmul(b,b),f_monic),a)==[Z]
def jac_add_monic(D1,D2):
    global F
    Fold=F;F=f_monic
    try:
        return reduce(compose(D1,D2))
    finally:
        F=Fold
