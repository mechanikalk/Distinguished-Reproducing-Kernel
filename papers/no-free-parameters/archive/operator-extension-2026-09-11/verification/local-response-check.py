#!/usr/bin/env python3
"""Exact symbolic checks for kernel-local-response.tex (requires SymPy).

These verify the signed local representation, not its realization as T_K.
The real coordinates are x1,y1,x2,y2; J sends dx-directions to dy-directions.
"""
import sympy as s

x = s.Matrix(s.symbols("x1 y1 x2 y2", real=True))
z = s.Matrix([x[0] + s.I*x[1], x[2] + s.I*x[3]])
J = s.diag(s.Matrix([[0, -1], [1, 0]]),
           s.Matrix([[0, -1], [1, 0]]))
origin = {v: 0 for v in x}
checked = 0


def zero(expression):
    global checked
    assert s.factor(expression) == 0, expression
    checked += 1


for eps in (-1, 1):
    D = 1 + eps*x.dot(x)
    E = s.Rational(3, 2)*eps*s.log(D)
    for i in range(4):
        zero(s.diff(E, x[i]) - 3*x[i]/D)
        for j in range(4):
            target = 3*int(i == j)/D - 6*eps*x[i]*x[j]/D**2
            zero(s.diff(E, x[i], x[j]) - target)
            zero(s.diff(E, x[i], x[j]).subs(origin) - 3*int(i == j))

    # A = 3 sum_j(x_j dy_j-y_j dx_j)/D, in ordered real coordinates.
    A = 3*(J*x)/D
    F = s.Matrix(4, 4, lambda i, j:
                 s.diff(A[j], x[i]) - s.diff(A[i], x[j]))
    # h_ij = delta_ij/D - eps*bar(z_i)*z_j/D^2.
    h = s.eye(2)/D - eps*z.conjugate()*z.T/D**2
    dz = s.Matrix([[1, s.I, 0, 0], [0, 0, 1, s.I]])
    g = 4*s.re(dz.T*h*dz.conjugate())
    omega_g = J.T*g  # omega(U,V)=g(JU,V).
    for i in range(4):
        for j in range(4):
            zero(F[i, j] - s.Rational(3, 2)*omega_g[i, j])

    # First-endpoint phase derivative of log K, before the diagonal.
    u = s.Matrix(s.symbols("u1 v1 u2 v2", real=True))
    w = s.Matrix([u[0]+s.I*u[1], u[2]+s.I*u[3]])
    B = 1 + eps*(z.T*w.conjugate())[0]
    diagonal = dict(zip(u, x))
    for i in range(4):
        endpoint = 3*eps*s.diff(B, x[i])/B
        zero(s.im(s.simplify(endpoint.subs(diagonal))) - A[i])

r = s.symbols("r", real=True)
for eps, radial_E in [(-1, 3*s.log(s.cosh(r/2))),
                      (1, -3*s.log(s.cos(r/2)))]:
    zero(s.series(radial_E, r, 0, 6).removeO()
         - s.Rational(3, 8)*r*r - eps*s.Rational(1, 64)*r**4)

print(f"Exact signed local-response identities checked: {checked}")
print("Both signs: flat gradient/Hessian and intrinsic origin scale agree.")
print("Endpoint phase gives A; dA=(3/2) omega_g for g=4 Re h.")
print("Geodesic Taylor coefficients: 3 r^2/8 + epsilon r^4/64.")
