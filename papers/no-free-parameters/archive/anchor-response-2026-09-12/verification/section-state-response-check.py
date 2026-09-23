#!/usr/bin/env python3
"""Independent exact checks for section-state-candidate.tex (requires SymPy).

The Hilbert inner product is linear first.  Its two-point coherent overlap
is G(x,y)=K(y,x)/sqrt(K(x,x)K(y,y)), with antiholomorphic first argument.
These checks concern the explicit section candidate, not its identification
with the full whole-state operator.  Real coordinates are x1,y1,x2,y2.
"""
import sympy as s

x = s.Matrix(s.symbols("x1 y1 x2 y2", real=True))
y = s.Matrix(s.symbols("v1 w1 v2 w2", real=True))
z = s.Matrix([x[0] + s.I*x[1], x[2] + s.I*x[3]])
w = s.Matrix([y[0] + s.I*y[1], y[2] + s.I*y[3]])
J = s.diag(s.Matrix([[0, -1], [1, 0]]),
           s.Matrix([[0, -1], [1, 0]]))
dz = s.Matrix([[1, s.I, 0, 0], [0, 0, 1, s.I]])
diagonal = dict(zip(y, x))
checked = 0


def zero(expression):
    global checked
    remainder = s.factor(expression)
    assert remainder == 0, remainder
    checked += 1


def at_diagonal(expression):
    return s.factor(expression.subs(diagonal))


for eps in (-1, 1):
    D = 1 + eps*x.dot(x)
    Dy = 1 + eps*y.dot(y)
    # This B has the order K(y,x), not the opposite endpoint convention.
    B = 1 + eps*(w.T*z.conjugate())[0]
    A = 3*(J*x)/D
    h = s.eye(2)/D - eps*z.conjugate()*z.T/D**2
    g = 4*s.re(dz.T*h*dz.conjugate())
    omega_g = J.T*g

    # Derivatives of log G; G(x,x)=1, so mixed G_xy=L_xy+L_x L_y.
    Lx = [3*eps*s.diff(B, q)/B
          - s.Rational(3, 2)*eps*s.diff(D, q)/D for q in x]
    Ly = [3*eps*s.diff(B, q)/B
          - s.Rational(3, 2)*eps*s.diff(Dy, q)/Dy for q in y]
    for i in range(4):
        zero(at_diagonal(Lx[i]) + s.I*A[i])
        for j in range(4):
            Lxy = 3*eps*(s.diff(B, x[i], y[j])/B
                          - s.diff(B, x[i])*s.diff(B, y[j])/B**2)
            mixed_G = at_diagonal(Lxy) + at_diagonal(Lx[i])*at_diagonal(Ly[j])
            zero(s.re(mixed_G) - A[i]*A[j] - s.Rational(3, 4)*g[i, j])
            # Independent imaginary part checks the curvature orientation.
            zero(s.im(mixed_G) - s.Rational(3, 4)*omega_g[i, j])

    # Differentiate the pointed contrast, then test the proposed metric gradient.
    E = s.Rational(3, 2)*eps*s.log(D)
    dE = s.Matrix([s.diff(E, q) for q in x])
    for i in range(4):
        zero((-J.T*dE)[i] - A[i])
        zero((g*(s.Rational(3, 4)*D*x))[i] - dE[i])

    R = D*(J*x)/(3*x.dot(x))  # Defined away from the anchor.
    zero(A.dot(R) - 1)
    F = s.Matrix(4, 4, lambda i, j:
                 s.diff(A[j], x[i]) - s.diff(A[i], x[j]))
    rho = s.symbols("rho", positive=True)
    p = {x[0]: rho, x[1]: 0, x[2]: 0, x[3]: 0}
    Dp = 1 + eps*rho**2
    Ap, Fp, Rp = A.subs(p), F.subs(p), R.subs(p)
    # At (rho,0), the sphere tangent is spanned by dy1,dx2,dy2.
    tangent = [1, 2, 3]
    for i in tangent:
        zero((Rp.T*Fp)[i])
        for j in tangent:
            standard_twoform = (-J)[i, j]
            zero(Fp[i, j] - 6*standard_twoform/Dp)
    contact_volume = Ap[1]*Fp[2, 3] - Ap[2]*Fp[1, 3] + Ap[3]*Fp[1, 2]
    zero(contact_volume - 18*rho/Dp**2)
    zero(Dp/(3*rho**2) * (6*s.pi*rho**2/Dp) - 2*s.pi)


# Obtain curve jets by differentiating the actual signed kernel and normalizer.
t = s.symbols("t", real=True)
tau, sigma = s.symbols("tau sigma", real=True)
xi_re = s.symbols("a1 b1 a2 b2", real=True)
eta_re = s.symbols("c1 d1 c2 d2", real=True)
xi = s.Matrix([xi_re[0]+s.I*xi_re[1], xi_re[2]+s.I*xi_re[3]])
eta = s.Matrix([eta_re[0]+s.I*eta_re[1], eta_re[2]+s.I*eta_re[3]])
u_re = s.symbols("p1 q1 p2 q2", real=True)
u = s.Matrix([u_re[0]+s.I*u_re[1], u_re[2]+s.I*u_re[3]])
curve = t*xi + t**2*eta/2
theta = t*tau + t**2*sigma/2
ell_xi = (u.T*xi.conjugate())[0]
ell_eta = (u.T*eta.conjugate())[0]
xi_norm2 = (xi.T*xi.conjugate())[0]
for eps in (-1, 1):
    Bcurve = 1 + eps*(u.T*curve.conjugate())[0]
    Dcurve = 1 + eps*(curve.T*curve.conjugate())[0]
    actual = s.exp(s.I*theta)*Bcurve**(3*eps)*Dcurve**(-s.Rational(3, 2)*eps)
    zero(s.diff(actual, t).subs(t, 0) - (s.I*tau+3*ell_xi))
    target_second = (s.I*sigma-tau**2+3*ell_eta+6*s.I*tau*ell_xi
                     +(9-3*eps)*ell_xi**2-3*xi_norm2)
    zero(s.diff(actual, t, 2).subs(t, 0) - target_second)


# Independent polar integrals for monomial norms.  Put |u1|^2=r*q and
# |u2|^2=r*(1-q); after angle integration dV=pi^2*r dr dq.
r, q = s.symbols("r q", nonnegative=True)
phi = s.symbols("phi", real=True)
angular_cross = s.integrate(s.exp(s.I*phi), (phi, 0, 2*s.pi))/(2*s.pi)
zero(angular_cross)
for eps in (-1, 1):
    moments = {}
    for a, b in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)]:
        simplex = s.integrate(q**a*(1-q)**b, (q, 0, 1))
        if eps == -1:
            radial = 2*s.integrate(r**(a+b+1), (r, 0, 1))
            target = 2*s.factorial(a)*s.factorial(b)/s.factorial(a+b+2)
        else:
            radial = 20*s.integrate(r**(a+b+1)/(1+r)**6, (r, 0, s.oo))
            target = s.factorial(a)*s.factorial(b)*s.factorial(3-a-b)/6
        moments[a, b] = radial*simplex
        zero(moments[a, b]-target)
    norm_ell = (xi_re[0]**2+xi_re[1]**2)*moments[1, 0] \
               + (xi_re[2]**2+xi_re[3]**2)*moments[0, 1]
    zero(norm_ell-xi_norm2/3)
    zero(tau**2*moments[0, 0]+9*norm_ell-(tau**2+3*xi_norm2))

print(f"Exact signed section-state response identities checked: {checked}")
print("Two-point Hilbert overlap: phase sign and all 16 metric/curvature components agree on both branches.")
print("Direct coherent-kernel differentiation reproduces general first and second curve jets.")
print("Polar monomial integrals verify the coherent tangent norm independently.")
print("Pointed contrast gradient, phase form, Reeb normalization, contact restriction and phase period agree.")
print("These checks do not establish full whole-state closure or select an admitted state domain.")
