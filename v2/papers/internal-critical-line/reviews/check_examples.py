"""Independent finite tests of formulas in the paper, never used in a proof.
Run with Python 3 and NumPy. All spectral tests below are numerical checks.
"""
from itertools import product
from math import sqrt
import numpy as np

def check(a,b,tol=2e-7):
    assert abs(a-b)<=tol*(1+abs(a)+abs(b)), (a,b)

def upper(a,b):
    assert a<=b+2e-8*(1+abs(a)+abs(b)), (a,b)

def product_matrix(lengths,z):
    M=np.eye(2,dtype=complex)
    for a in lengths:
        M=np.array([[a*a+z,1],[z,1]],complex)@M
    return M

def folded(lengths):
    m=len(lengths)
    D=np.zeros((2*m,2*m-1))
    F=np.zeros((m,m),dtype=complex)
    for j,a in enumerate(list(lengths)*2):
        if j>0:D[j,j-1]-=a
        if j<2*m-1:D[j,j]+=1
        if j<m:
            F[j,j]-=a
            F[j,(j+1)%m]+=1 if j<m-1 else 1j
    return D.T@D,F.conj().T@F

def test_word(a):
    m=len(a)
    L,twist=folded(a)
    z=1.35+1.72j
    M=product_matrix(a,z)
    v=M[0,1]
    tau=M.trace()
    check(np.linalg.det(L+z*np.eye(2*m-1)),v*tau)
    check(np.linalg.det(twist+z*np.eye(m)),tau)
    check(np.linalg.inv(L+z*np.eye(2*m-1))[m-1,m-1], v/tau)
    vals,vecs=np.linalg.eigh(twist)
    for j,r in enumerate(vals):
        upper(min(abs(sqrt(r)-k) for k in a),1.)
        A=np.eye(2); B=np.zeros((2,2)); G=np.array([[1,0],[1,0]])
        for k in a:
            mat=np.array([[k*k-r,1],[-r,1]])
            A,B=mat@A,mat@B+G@A
        check(A.trace(),0,tol=1e-5)
        check(A[0,1]/B.trace(),abs(vecs[0,j])**2,tol=1e-6)
    return len(vals)

def test_growth(a,w):
    m=len(a); z=-w*w; y=abs(w.imag); R=np.prod(a); B=y+sqrt(1+y*y)
    M=product_matrix(a,z)
    tau=M.trace()
    if min(a)>=1: # The boundary normalization in Theorem 6.2 requires n_j >= 1.
        upper(4*y*y,abs(tau)**2/(1+R*R))
    upper(B**m-B**(-m),abs(tau)/R)
    dist=min(abs(w-sign*k) for k in a for sign in (-1,1))
    if dist>1:upper(dist**m-dist**(-m),abs(tau)/R)
    if not y:return
    rho=max(abs(np.roots([1,-tau/R,1])))
    nu=sqrt(1+abs(w)**2)
    d2=(np.array(a)-nu**2/np.array(a))**2
    kappa=y*y/(1+y*y)
    def logphi(t):
        return np.arccosh(1+2*y*y+t/2)
    lower=sum(logphi(kappa*d2))
    higher=sum(logphi(d2))
    upper(lower,2*np.log(rho))
    upper(2*np.log(rho),higher)
    if w.real==0 and np.allclose(a,a[0]):check(2*np.log(rho),higher)
    if w.real==0 and np.allclose(np.array(a)*np.roll(a,1),nu*nu):
        check(2*np.log(rho),lower)
    return abs(tau)/R/(B**m-B**(-m))

def local_bounds():
    rng=np.random.default_rng(23408)
    for _ in range(2000):
        y=rng.uniform(.06,4)
        w=rng.uniform(-7,7)+1j*y
        a=10**rng.uniform(-1.5,1.5)
        nu2=1+abs(w)**2
        D=(a-nu2/a)**2
        H=np.array([[y,1j],[-1j,-y]])/2
        B=y+sqrt(1+y*y)
        T=np.array([[a*a-w*w,w],[-w,1]])/a
        r=np.array([1,-1j*B])
        L=np.array([r@T,r])
        C=T.conj().T@H@T
        check(np.linalg.norm(C-B**2*H-y/2*L.conj().T@L)/(1+np.linalg.norm(C)),0,1e-10)
        for h,d in ((H,D*y*y/(1+y*y)),(np.eye(2),D)):
            q=np.exp(np.arccosh(1+2*y*y+d/2))
            A=T.conj().T@h@T-q*h
            if h[0,1]==0: A=-A
            eig=np.linalg.eigvalsh(A)/(1+q*np.linalg.norm(h))
            check(eig[0],0,1e-9)
            upper(0,eig[1])

def alternating_test():
    count=0
    for alphabet in [(sqrt(2),sqrt(5),3,sqrt(13)), (.4, .9, 1.6, 5)]:
        for a,b in zip(alphabet,alphabet[1:]):
            if a*b<=1:continue
            z=a*b-1
            q0=2+4*z+z/(1+z)*(b-a)**2
            q=(q0+sqrt(q0*q0-4))/2
            for m in [2,4,6]:
                target=q**(m//2)+q**(-m//2)
                for word in product(alphabet,repeat=m):
                    val=(product_matrix(word,z).trace()/np.prod(word)).real
                    upper(target,val)
                    minimizer=word in ((a,b)*(m//2),(b,a)*(m//2))
                    assert (abs(val/target-1)<1e-10)==minimizer
                    count+=1
    return count

def equality_checks():
    rng=np.random.default_rng(40619)
    count=0
    for _ in range(300):
        x=rng.uniform(1.2,7)*rng.choice([-1,1])
        y=rng.uniform(.08,3)
        r=sqrt(1+y*y)
        w=x+1j*y; B=y+r; nu=sqrt(1+abs(w)**2)
        a=10**rng.uniform(-1.1,1.1)
        V=np.diag([1j,1.])@np.array([[B,-1],[1,B]])/sqrt(2*r*B)
        A=(a*a+(r-1j*x)**2)/(2*r*a)
        beta=(nu*nu-a*a)/(2*r*a)
        T=np.array([[a*a-w*w,w],[-w,1]])/a
        H=np.array([[y,1j],[-1j,-y]])/2
        check(np.linalg.norm(V.conj().T@H@V-r/2*np.diag([1,-1])),0,1e-10)
        check(np.linalg.norm(V.conj().T@T@V-np.array([[B*A,beta],[beta,A.conjugate()/B]])),0,1e-9)
        b=nu*nu/a
        check((b*b+(r-1j*x)**2)/(2*r*b),(r-1j*x)/(r+1j*x)*A.conjugate())
        for m in (1,2,5):
            for a in (nu,sqrt(x*x-r*r) if abs(x)>r else None):
                if a is None: continue
                M=product_matrix([a]*m,-w*w)/a**m
                rho=max(abs(np.roots([1,-M.trace(),1])))
                D=(a-nu*nu/a)**2
                check(2*np.log(rho),m*np.arccosh(1+2*y*y+(y/r)**2*D/2),1e-8)
                count+=1
    print(f"Passed 300 changes of basis and {count} non-imaginary lower equality cases.")

def checks():
    equality_checks()
    local_bounds()
    count=alternating_test()
    print(f"Passed 2000 local pencil tests and {count} candidate minimizers and competitors.")
    words=energies=roots=0
    for m in range(1,6):
        for a in product((sqrt(2),sqrt(5),3.),repeat=m):
            roots+=test_word(a); words+=1
            for w in (-2.25,0,2.6j,3.1-0.73j,0.35+0.05j,-4.7+0.8j,1+1j):
                test_growth(a,w); energies+=1
    rng=np.random.default_rng(25011)
    for _ in range(2000):
        a=10**rng.uniform(-3.,3.,size=rng.integers(1,13))
        w=rng.uniform(-10,10)+1j*10**rng.uniform(-3,1.2)
        test_growth(a,w)
    for m in range(2,41):
        angle=np.pi/(2*m)
        w=sqrt(5)*np.sin(angle)+1j*sqrt(5*np.cos(angle)**2-1)
        check(test_growth([sqrt(5)]*m,w),1,tol=1e-8)
    print(f"Passed {words} words, {roots} spectral points, {energies} energy checks, 2000 varied lists and 39 equality checks.")
if __name__=="__main__":checks()
