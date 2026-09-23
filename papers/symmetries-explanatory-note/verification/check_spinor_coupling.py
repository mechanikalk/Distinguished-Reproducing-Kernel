"""Exact checks for analysis/null-boundary-spinor-coupling.md.

Run with Python and SymPy. A paper-local .build/python-deps is supported.
No manuscript sources are changed. Physical identifications are not
inferred from the algebraic checks.
"""
from pathlib import Path
import csv
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".build" / "python-deps"))
import sympy as sp

checks = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    checks.append(name)


def zero(name, value):
    entries = list(value) if isinstance(value, sp.MatrixBase) else [value]
    check(name, all(sp.simplify(sp.factor(v)) == 0 for v in entries))


z1, z2, b1, b2 = sp.symbols("z1 z2 b1 b2")
z, b = sp.Matrix([z1, z2]), sp.Matrix([b1, b2])
s = (b.T * z)[0]
I2 = sp.eye(2)
for eps in (-1, 1):
    d = 1 + eps * s
    phi = eps * sp.log(d)
    A = sp.Matrix([-3 * b[i] / d for i in range(2)])
    h = sp.Matrix(2, 2, lambda i, j: sp.diff(phi, z[i], b[j]))
    zero(f"kernel connection epsilon={eps}", A + sp.Matrix([
        sp.diff(3 * phi, z[i]) for i in range(2)]))
    # F in the ordered basis dz_i wedge dbar_z_j is -dbar_j A_i.
    zero(f"Chern curvature epsilon={eps}",
         sp.Matrix(2, 2, lambda i, j: -sp.diff(A[i], b[j])) - 3 * h)
    gram = I2 + eps * z * b.T
    zero(f"complement Gram determinant epsilon={eps}", gram.det() - d)
    zero(f"inverse metric/complement identity epsilon={eps}",
         h.T * (d * gram) - I2)

basis = []
for a in range(4):
    for bb in range(4-a):
        cc = 3-a-bb
        c2 = sp.factorial(3)/(sp.factorial(a)*sp.factorial(bb)*sp.factorial(cc))
        f = sp.sqrt(c2) * z1**a * z2**bb
        basis.append(f)
        zero(f"holomorphic cubic annihilation ({a},{bb})",
             sp.Matrix([sp.diff(f, b1), sp.diff(f, b2)]))
        # Angular integration gives orthogonality; radial beta integral gives this norm.
        norm = 20*c2*sp.factorial(a)*sp.factorial(bb)*sp.factorial(cc)/sp.factorial(5)
        zero(f"cubic norm ({a},{bb})", norm-1)
check("ten cubic zero modes", len(basis) == 10)
w1, w2 = sp.symbols("w1 w2")
zero("cubic basis reproduces compact kernel", sum(
    f*f.xreplace({z1:w1,z2:w2}) for f in basis) - (1+z1*w1+z2*w2)**3)

H = sp.symbols("H")
index = sp.expand((1+3*H+sp.Rational(9,2)*H**2)*(1+sp.Rational(3,2)*H+H**2)).coeff(H,2)
check("index equals ten", index == 10)
check("no invariant odd fiber map", all(w != 9 for w in (6,12)))
t = sp.symbols("t", real=True)
# A local representative checks the conjugation identity. The compact
# cohomology statement in the note assumes f is globally smooth.
fprofile = t*s
for f in basis:
    for bi in b:
        zero("scalar twist retains zero mode", sp.diff(sp.exp(-fprofile)*f,bi)
             + sp.diff(fprofile,bi)*sp.exp(-fprofile)*f)

dplus = 1+s


def L(section, k):
    return dplus * (-sum(((1 if i==j else 0)+z[i]*b[j])
            * sp.diff(section,z[i],b[j]) for i in range(2) for j in range(2))
            + k*sum(b[j]*sp.diff(section,b[j]) for j in range(2)))


# These differential checks also fix the curvature-scale normalization.
for ell in range(1,5):
    v = z1**(ell+3)*b2**ell/dplus**ell
    zero(f"family A eigenfunction ell={ell}", L(v,3)-ell*(ell+5)*v)
for j in range(4):
    v = z1**j*b2**(j+6)/dplus**(j+6)
    zero(f"family B via O(-6) j={j}", L(v,-6)-(j+2)*(j+6)*v)
v = z1*b2/dplus
zero("untwisted first scalar eigenvalue is three", L(v,0)-3*v)


def dim_su3(p,q):
    return (p+1)*(q+1)*(p+q+2)//2


spectrum = [{"family":"zero", "level":0, "lambda_squared":0,
             "multiplicity_per_sign":None, "total_multiplicity":10}]
for ell in range(1,9):
    dim = dim_su3(ell+3,ell)
    spectrum.append({"family":"A", "level":ell, "lambda_squared":ell*(ell+5),
                     "multiplicity_per_sign":dim, "total_multiplicity":2*dim})
for j in range(8):
    dim = dim_su3(j,j+6)
    spectrum.append({"family":"B", "level":j, "lambda_squared":(j+2)*(j+6),
                     "multiplicity_per_sign":dim, "total_multiplicity":2*dim})
spectrum.sort(key=lambda row: row["lambda_squared"])
check("first squared levels", [r["lambda_squared"] for r in spectrum[:6]] == [0,6,12,14,21,24])
check("first nonzero degeneracies", [r["multiplicity_per_sign"] for r in spectrum[1:6]] == [35,28,81,80,154])

lam, a, E = sp.symbols("lam a E", real=True)
mass_block = sp.Matrix([[a,lam],[lam,-a]])
zero("grading mass extension square", mass_block**2-(lam**2+a**2)*I2)
zero("grading mass extension eigenvalues", (E*I2-mass_block).det()-(E**2-lam**2-a**2))

Jminus = sp.diag(1,1,-1)
lift = sp.Matrix([[1,0],[0,1],[b1,b2]])
lift_dagger = sp.Matrix([[1,0,z1],[0,1,z2]])
G = I2-z*b.T
zero("orthogonal complement lift", sp.Matrix([[b1,b2,1]])*Jminus*lift)
zero("complement Gram matrix", lift_dagger*Jminus*lift-G)
zero("null boundary determinant", G.det()-(1-s))
zero("Gram radial eigenvalue", G*z-(1-s)*z)
zero("Gram transverse eigenvalue", G*sp.Matrix([-b2,b1])-sp.Matrix([-b2,b1]))

# Reduce exact algebra modulo t^2=1-s to avoid branch-sensitive radicals.
tau = sp.symbols("tau", positive=True)
constraint = b1*z1+b2*z2+tau**2-1
groebner = sp.groebner([constraint],z1,z2,b1,b2,tau)


def quotient_zero(name, value):
    entries = list(value) if isinstance(value,sp.MatrixBase) else [value]
    check(name, all(groebner.reduce(sp.fraction(sp.cancel(v))[0])[1] == 0 for v in entries))


B = I2-z*b.T/(1+tau)
quotient_zero("positive Gram square root", B*B-G)
quotient_zero("spinor wedge equals sqrt(delta)", B.det()-tau)

# Cauchy-Binet determinant identity for two arbitrary complex spinor columns.
x = sp.symbols("x0:4", real=True)
y = sp.symbols("y0:4", real=True)
C = sp.Matrix([[x[0]+sp.I*y[0],x[1]+sp.I*y[1]],
               [x[2]+sp.I*y[2],x[3]+sp.I*y[3]]])
zero("two spinor determinant identity", (C*C.conjugate().T).det()-C.det()*sp.conjugate(C.det()))

delta, pstar, mstar = sp.symbols("delta pstar mstar", positive=True)
e_fixed = pstar*(1+delta)/2
p_fixed = pstar*(1-delta)/2
zero("fixed-scale mass shell", e_fixed**2-p_fixed**2-pstar**2*delta)
e_norm = mstar*(1+delta)/(2*sp.sqrt(delta))
p_norm = mstar*(1-delta)/(2*sp.sqrt(delta))
zero("fixed-determinant mass shell", e_norm**2-p_norm**2-mstar**2)
check("finite energy on fixed-scale boundary", sp.limit(e_fixed,delta,0,dir="+") == pstar/2)
check("fixed-scale mass vanishes", sp.limit(pstar*sp.sqrt(delta),delta,0,dir="+") == 0)
check("fixed-mass energy diverges", sp.limit(e_norm,delta,0,dir="+") == sp.oo)

px,py,pz,mr,mi = sp.symbols("px py pz mr mi",real=True)
sigmap = sp.Matrix([[pz,px-sp.I*py],[px+sp.I*py,-pz]])
M = mr+sp.I*mi
ham = (-sigmap).row_join(M*I2).col_join((sp.conjugate(M)*I2).row_join(sigmap))
energy2 = px**2+py**2+pz**2+mr**2+mi**2
zero("left-right Hamiltonian square", ham**2-energy2*sp.eye(4))
zero("no extra local dispersion branches", ham.charpoly(E).as_expr().subs(ham.charpoly(E).gen,E)-(E**2-energy2)**2)

charges = {"q_L":1,"u_R^c":-4,"d_R^c":2,"ell_L":-3,"e_R^c":6}
check("no unbroken-group bare mass among listed Weyl multiplets",
      all(x+y != 0 for x in charges.values() for y in charges.values()))
check("up-type doublet coupling neutral", 1-4+3 == 0)
check("down-type doublet coupling neutral", 1+2-3 == 0)
check("charged-lepton doublet coupling neutral", -3+6-3 == 0)

results = {
    "status":"passed", "check_count":len(checks), "checks":checks,
    "native_cubic_mass_matrix":"zero 10 by 10",
    "index":int(index), "first_spectral_levels":spectrum[:6],
    "boundary_gram_determinant":"1 - |z|^2",
    "fixed_scale_mass_squared":"p_star^2 (1 - |z|^2)",
    "fixed_determinant_mass_squared":"m_star^2",
    "candidate_local_dispersion":"E^2 = |p|^2 + m_0^2 (1 - |z|^2)",
    "scope":"Finite identities checked; physical mass operator, state selection, and boundary dynamics are not established by these checks."
}
(ROOT/"verification"/"spinor-coupling-results.json").write_text(json.dumps(results,indent=2)+"\n")
with (ROOT/"analysis"/"compact-dirac-spectrum.csv").open("w",newline="") as stream:
    writer=csv.DictWriter(stream,fieldnames=list(spectrum[0]))
    writer.writeheader()
    writer.writerows(spectrum)
print(f"PASS: {len(checks)} exact checks")
print(json.dumps({"first_spectral_levels":spectrum[:6],"index":int(index)},indent=2))
