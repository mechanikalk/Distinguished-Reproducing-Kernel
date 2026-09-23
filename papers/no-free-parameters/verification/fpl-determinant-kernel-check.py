#!/usr/bin/env python3
"""Symbolic checks of the signed metric and determinant kernel conventions.

Requires SymPy. z and q are independent holomorphic/antiholomorphic variables.
These checks verify the explicit representation, not DRK class coverage.
"""
import sympy as s

z1, z2, q1, q2 = s.symbols('z1 z2 q1 q2')
z = s.Matrix([z1, z2])
q = s.Matrix([q1, q2])
checks = 0


def zero(expr):
    global checks
    reduced = s.factor(expr)
    assert reduced == 0, reduced
    checks += 1


for eps in [-1, 1]:
    D = 1 + eps * (z1*q1 + z2*q2)
    potential = eps*s.log(D)
    h = s.Matrix(2, 2, lambda i, j: s.diff(potential, z[i], q[j]))
    zero(h.det() - D**-3)
    kernel = D**(3*eps)
    for i in range(2):
        for j in range(2):
            zero(s.diff(s.log(kernel), z[i], q[j]) - 3*h[i, j])

    # A nontrivial holomorphic isometry in each branch's affine chart.
    a = s.Rational(3, 5)
    c = s.sqrt(1 + eps*a*a)
    Fz = s.Matrix([(z1-a)/(1+eps*a*z1), c*z2/(1+eps*a*z1)])
    Fq = s.Matrix([(q1-a)/(1+eps*a*q1), c*q2/(1+eps*a*q1)])
    jz = s.factor(Fz.jacobian(z).det())
    jq = s.factor(Fq.jacobian(q).det())
    zero(jz - c**3/(1+eps*a*z1)**3)
    transformed_pair = 1 + eps*(Fz.dot(Fq))
    zero(transformed_pair**(3*eps) - (jz*jq)**eps*kernel)

# Standard overlap of projective affine charts: canonical degree -3.
chart = s.Matrix([1/z1, z2/z1])
zero(chart.jacobian(z).det() + z1**-3)

print('Signed determinant and kernel verification')
print(f'Exact symbolic identities checked: {checks}')
print('Both signs: det(h)=D^-3; Hessian(log K)=3h.')
print('Both signs: nontrivial isometry Jacobian and kernel covariance agree.')
print('Projective chart Jacobian is -z1^-3, with anticanonical degree 3.')
print('PASS: all identities vanish exactly after symbolic simplification.')
print('Scope: explicit determinant representation, not a DRK existence theorem.')
