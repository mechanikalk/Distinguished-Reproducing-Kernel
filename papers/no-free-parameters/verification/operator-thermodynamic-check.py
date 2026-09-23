#!/usr/bin/env python3
"""Exact checks of the extended FPL's operator and thermodynamic formulas.

Requires SymPy. These calculations test explicit formulas, not the existence
of a full admitted whole-state closure solution.
"""
from math import factorial
import sympy as s

checks = 0


def equal(left, right):
    global checks
    assert s.simplify(left - right) == 0, (left, right)
    checks += 1


t, beta, p = s.symbols("t beta p", real=True)
x = s.Rational(3, 2)*beta-p+1
# The flat C^2 radial integral divided by C*pi^2 is B(2,x).
q = s.symbols("q", positive=True)
equal(s.integrate((1-t)*t**(q-1), (t, 0, 1)), 1/(q*(q+1)))
Z = 2/(x*(x+1))  # C=2/pi^2
U = -s.diff(s.log(Z), beta)
variance = s.diff(s.log(Z), beta, 2)
equal(U, s.Rational(3, 2)*(1/x+1/(x+1)))
equal(variance, s.Rational(9, 4)*(1/x**2+1/(x+1)**2))
S = beta*U+s.log(Z)
equal(s.diff(S, beta), beta*s.diff(U, beta))
equal(Z.subs(p, 4), Z.subs({p: 3, beta: beta-s.Rational(2, 3)}))
equal(Z.subs({p: 4, beta: s.Rational(8, 3)}), 1)
equal(U.subs({p: 4, beta: s.Rational(8, 3)}), s.Rational(9, 4))
equal(variance.subs({p: 4, beta: s.Rational(8, 3)}), s.Rational(45, 16))

# Compact invariant probability volume: t=|v_0|^2 has Beta(1,2) law.
for m in range(9):
    equal(s.integrate(2*t**m*(1-t), (t, 0, 1)),
          s.Rational(2, (m+1)*(m+2)))
equal(10*s.integrate(2*t**3*(1-t), (t, 0, 1)), 1)
equal(10*s.integrate(2*t**3*(t-s.Rational(1, 3))*(1-t), (t, 0, 1)),
      s.Rational(1, 2)*(1-s.Rational(1, 3)))

# Exact two-step compact kernel from angular and Dirichlet moments.
two_step = sum(s.Rational(20, factorial(8))*s.binomial(3, j)**2
               *factorial(3+j)*factorial(3-j)
               *t**j*(1-t)**(3-j) for j in range(4))
target = (1+9*t+9*t*t+t**3)/56
equal(s.expand(two_step), target)
equal(10*s.integrate(2*target*(1-t), (t, 0, 1)), 1)
equal(target.subs(t, 0), s.Rational(1, 56))
equal(target.subs(t, 1), s.Rational(5, 14))
assert all(c >= 0 for c in s.Poly(s.diff(target, t), t).all_coeffs())
checks += 1
equal(10*target.subs(t, 0), s.Rational(5, 28))
equal(1-10*target.subs(t, 0), s.Rational(23, 28))

# Off-center tests of the compact half-mode using exact homogeneous moments.
u = s.symbols("u0:3")
ub = s.symbols("b0:3")


def integrate_projective(poly):
    result = s.S.Zero
    for powers, coefficient in s.Poly(s.expand(poly), *(u+ub)).terms():
        a, b = powers[:3], powers[3:]
        if a == b:
            result += coefficient*s.Rational(
                20*factorial(a[0])*factorial(a[1])*factorial(a[2]),
                factorial(sum(a)+2))
    return s.simplify(result)


for v in [(s.Rational(3, 5), s.Rational(4, 5), 0),
          (s.Rational(1, 3), s.Rational(2, 3), s.Rational(2, 3))]:
    equal(sum(c*c for c in v), 1)
    kernel = (sum(v[i]*u[i] for i in range(3))
              *sum(v[i]*ub[i] for i in range(3)))**3
    equal(integrate_projective(kernel), 1)
    equal(integrate_projective(kernel*(u[0]*ub[0]-s.Rational(1, 3))),
          s.Rational(1, 2)*(v[0]**2-s.Rational(1, 3)))

# Exact cutoff confirms logarithmic, rather than power, divergence at beta=2.
delta = s.symbols("delta", positive=True)
cutoff = -1+delta-s.log(delta)
equal(s.diff(cutoff, delta), -(1-delta)/delta)
equal(cutoff.subs(delta, 1), 0)
assert s.limit(cutoff, delta, 0, dir="+") == s.oo
checks += 1

# Reference-point transition and Gibbs density against mu_*.
D = s.symbols("D", positive=True)
E = -s.Rational(3, 2)*s.log(D)
equal(s.exp(-s.Rational(8, 3)*E), D**4)
equal(D**3*D**(-3), 1)
equal(D**4*D**(-4), 1)
equal(s.exp(s.Rational(2, 3)*E), 1/D)

print(f"Exact operator and thermodynamic checks passed: {checks}")
print("Compact two-step overlap: (1+9t+9t^2+t^3)/56.")
print("Two-step minorization: 5/28; L1 contraction bound: 23/28.")
print("Compact nonconstant mode: eigenvalue 1/2, checked off center.")
print("Gibbs parameter shift: beta_mu = beta_nu + 2/3.")
print("Reference-point transition: normalized mu_*-Gibbs density at beta=8/3.")
print("Direct overlap integration against mu_* diverges logarithmically.")
