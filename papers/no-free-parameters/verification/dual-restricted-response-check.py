#!/usr/bin/env python3
"""Exact local checks for the dual/restricted-transport extension.

The finite calculations below check explicit formulas and ranks.  They do
not prove that the joint datum selects a product state space, a relative
Hom line, a leaf domain, or unrestricted anchor transport.  SymPy 1.14.0.
"""
import sympy as s

checked = 0
groups = []


def zero(expression):
    global checked
    result = s.factor(expression)
    assert result == 0, result
    checked += 1


def matrix_zero(matrix):
    for entry in matrix:
        zero(entry)


def exact_rank(matrix, rank):
    global checked
    actual = matrix.rank()
    assert actual == rank, (actual, rank)
    checked += 1


def finish_group(name, previous):
    groups.append((name, checked - previous))
    return checked


previous = checked
# Polynomial verification on arbitrary unit vectors and arbitrary U(2)
# matrices.  Relations are only the two unit norms and the phase norm.
ar, ai, br, bi, nr, ni, mr, mi, cr, ci, pr, pi = s.symbols(
    "ar ai br bi nr ni mr mi cr ci pr pi", real=True)
a, b = ar+s.I*ai, br+s.I*bi
n, m = nr+s.I*ni, mr+s.I*mi
phase, beta = cr+s.I*ci, pr+s.I*pi
variables = (ar, ai, br, bi, nr, ni, mr, mi, cr, ci, pr, pi)
relations = s.groebner([
    ar**2+ai**2+br**2+bi**2-1,
    nr**2+ni**2+mr**2+mi**2-1,
    cr**2+ci**2-1,
    pr**2+pi**2-1,
], *variables)


def unit_zero(expression):
    numerator = s.together(s.expand(expression)).as_numer_denom()[0]
    for component in (s.re(numerator), s.im(numerator)):
        remainder = relations.reduce(s.expand(component))[1]
        zero(remainder)


def jcomp(vector):
    return s.Matrix([-s.conjugate(vector[1]), s.conjugate(vector[0])])


A = phase*s.Matrix([[a, b], [-s.conjugate(b), s.conjugate(a)]])
nu = s.Matrix([n, m])
detA = phase**2
for value in A.conjugate().T*A-s.eye(2):
    unit_zero(value)
unit_zero(A.det()-detA)
for eps in (-1, 1):
    delta = beta if eps == 1 else s.conjugate(beta)
    frame = s.Matrix.hstack(nu, delta*jcomp(nu))
    for value in frame.conjugate().T*frame-s.eye(2):
        unit_zero(value)
    unit_zero(frame.det()-delta)
    newbeta = detA*beta if eps == 1 else s.conjugate(detA)*beta
    newdelta = newbeta if eps == 1 else s.conjugate(newbeta)
    newnu = A*nu
    newframe = s.Matrix.hstack(newnu, newdelta*jcomp(newnu))
    for value in newframe-A*frame:
        unit_zero(value)
    # Reconstruct the original U(2) matrix from its first column and
    # determinant: this verifies surjectivity of the frame construction.
    reconstructed = s.Matrix.hstack(A[:, 0], detA*jcomp(A[:, 0]))
    for value in reconstructed-A:
        unit_zero(value)
previous = finish_group("U(2) frame, determinant character and covariance", previous)


# Trace the actual Chern/Levi-Civita curvature from the signed metric.
z1, z2, zb1, zb2 = s.symbols("z1 z2 zb1 zb2")
z, zb = s.Matrix([z1, z2]), s.Matrix([zb1, zb2])
for eps in (-1, 1):
    D = 1+eps*(z.T*zb)[0]
    h = s.eye(2)/D-eps*zb*z.T/D**2
    for i in range(2):
        gamma = h.inv()*h.diff(z[i])
        for j in range(2):
            trace_R = -s.diff(s.trace(gamma), zb[j])
            # F_ij=3*i*h_ij, so -i*eps*F_ij=3*eps*h_ij.
            zero(trace_R-3*eps*h[i, j])
previous = finish_group("Metric curvature trace tr_C R = -i epsilon F", previous)


# The standard isotropy action [s:v] -> [s:Av] on CP^2.
rho = s.symbols("rho", positive=True)
generators = [s.I*s.eye(2), s.I*s.diag(1, -1),
              s.Matrix([[0, 1], [-1, 0]]),
              s.Matrix([[0, s.I], [s.I, 0]])]


def real_vector(vector):
    return s.Matrix([part for x in vector for part in (s.re(x), s.im(x))])


v = s.Matrix([rho, 0])
affine_actions = s.Matrix.hstack(*[real_vector(X*v) for X in generators])
exact_rank(affine_actions, 3)
exact_rank(affine_actions.subs(rho, 0), 0)
zero(affine_actions[:, 0].dot(s.Matrix([rho, 0, 0, 0])))
for X in generators:
    zero(s.re((v.conjugate().T*X*v)[0]))
# At infinity [0:1:0], the CP^1 affine coordinate is v2/v1.
infinity_actions = s.Matrix.hstack(*[
    s.Matrix([s.re(X[1, 0]), s.im(X[1, 0])]) for X in generators])
exact_rank(infinity_actions, 2)
previous = finish_group("Compact-dual isotropy orbit ranks", previous)


# Genuine mixed kernel: four complex coordinates, product reproducing
# norm, and separate positive metric blocks.  Formal conjugate variables
# are independent for Wirtinger differentiation.
w1, w2, wb1, wb2 = s.symbols("w1 w2 wb1 wb2")
w, wb = s.Matrix([w1, w2]), s.Matrix([wb1, wb2])
Dm, Dp = 1-(z.T*zb)[0], 1+(w.T*wb)[0]
logdiag = -3*s.log(Dm)+3*s.log(Dp)
hminus = s.eye(2)/Dm+zb*z.T/Dm**2
hplus = s.eye(2)/Dp-wb*w.T/Dp**2
expected = s.diag(3*hminus, 3*hplus)
zz, zzbar = list(z)+list(w), list(zb)+list(wb)
for i in range(4):
    for j in range(4):
        zero(s.diff(logdiag, zz[i], zzbar[j])-expected[i, j])

x = s.Matrix(s.symbols("x1 y1 x2 y2", real=True))
y = s.Matrix(s.symbols("v1 w1 v2 w2", real=True))
J2 = s.Matrix([[0, -1], [1, 0]])
J4 = s.diag(J2, J2)
Am = 3*J4*x/(1-x.dot(x))
Ap = 3*J4*y/(1+y.dot(y))
allcoords, product_A = list(x)+list(y), s.Matrix.vstack(Am, Ap)
Fm = s.Matrix(4, 4, lambda i, j: s.diff(Am[j], x[i])-s.diff(Am[i], x[j]))
Fp = s.Matrix(4, 4, lambda i, j: s.diff(Ap[j], y[i])-s.diff(Ap[i], y[j]))
product_F = s.Matrix(8, 8, lambda i, j:
                     s.diff(product_A[j], allcoords[i])
                     -s.diff(product_A[i], allcoords[j]))
matrix_zero(product_F-s.diag(Fm, Fp))

r, t = s.symbols("r t", nonnegative=True)


def polar_norm(eps, alpha):
    i, j = alpha
    simplex = s.integrate(t**i*(1-t)**j, (t, 0, 1))
    radial = (2*s.integrate(r**(i+j+1), (r, 0, 1)) if eps == -1 else
              20*s.integrate(r**(i+j+1)/(1+r)**6, (r, 0, s.oo)))
    return radial*simplex


negative_degrees = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]
compact_degrees = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (3, 0)]
negative_norms = {ab: polar_norm(-1, ab) for ab in negative_degrees}
compact_norms = {ab: polar_norm(1, ab) for ab in compact_degrees}
for ab, normminus in negative_norms.items():
    for cd, normplus in compact_norms.items():
        a1, a2 = ab
        b1, b2 = cd
        # Coefficients are read independently from the two kernel series.
        kminus = s.factorial(a1+a2+2)/(2*s.factorial(a1)*s.factorial(a2))
        kplus = 6/(s.factorial(b1)*s.factorial(b2)*s.factorial(3-b1-b2))
        zero(normminus*normplus*kminus*kplus-1)
angle = s.symbols("angle", real=True)
for degree_difference in (-3, -1, 1, 2):
    zero(s.integrate(s.exp(s.I*degree_difference*angle), (angle, 0, 2*s.pi)))
previous = finish_group("Mixed kernel metric/curvature and product polar moments", previous)


# Equal contrast pairs have a relative geometric weight, but the whole
# direct-sum generator has two distinct weights.
q = s.symbols("q", positive=True)
rm2, rp2 = (q-1)/q, q-1
km, kp = 1/(3*(q-1)), q/(3*(q-1))
zero((1-rm2)/(3*rm2)-km)
zero((1+rp2)/(3*rp2)-kp)
zero(kp-km-s.Rational(1, 3))
Qrelative = (kp-km)*J2
matrix_zero(Qrelative**2+s.eye(2)/9)
exact_rank(s.Matrix.hstack(s.Matrix([1, 0]), Qrelative*s.Matrix([1, 0])), 2)
Qwhole = s.diag(km*J2, kp*J2)
I4 = s.eye(4)
matrix_zero((Qwhole**2+km**2*I4)*(Qwhole**2+kp**2*I4))
flattened_powers = s.Matrix.hstack(*[s.Matrix(Qwhole**i).reshape(16, 1)
                                     for i in range(4)])
exact_rank(flattened_powers, 4)
matrix_zero(s.cos(6*s.pi/3)*s.eye(2)+s.sin(6*s.pi/3)*J2-s.eye(2))
for qvalue, period in [(s.Integer(2), 6*s.pi),
                       (s.Rational(3, 2), 6*s.pi),
                       (s.Rational(5, 2), 18*s.pi)]:
    for frequency in (km, kp):
        anglevalue = (period*frequency).subs(q, qvalue)
        zero(s.cos(anglevalue)-1)
        zero(s.sin(anglevalue))
# At q=5/2 the whole sum has not returned at the relative period 6*pi.
phase6m = (6*s.pi*km).subs(q, s.Rational(5, 2))
phase6p = (6*s.pi*kp).subs(q, s.Rational(5, 2))
zero(s.cos(phase6m)+s.Rational(1, 2))
zero(s.sin(phase6m)+s.sqrt(3)/2)
zero(s.cos(phase6p)-s.cos(phase6m))
zero(s.sin(phase6p)-s.sin(phase6m))
previous = finish_group("Equal-contrast relative weight versus whole direct sum", previous)


# The p=(b,c/|c|) fibers retain four endpoint directions.  Obtain the
# differential of the complex-overlap phase from the actual kernel,
# rather than declaring those directions to vanish.
theta, phi = s.symbols("theta phi", real=True)
zx = s.Matrix([x[0]+s.I*x[1], x[2]+s.I*x[3]])
wy = s.Matrix([y[0]+s.I*y[1], y[2]+s.I*y[3]])
centered = dict(zip(list(x)+list(y), [rho, 0, 0, 0, 0, 0, 0, 0]))
for eps in (-1, 1):
    D, Dy = 1+eps*x.dot(x), 1+eps*y.dot(y)
    B = 1+eps*(wy.T*zx.conjugate())[0]
    coords = list(x)+list(y)+[theta, phi]
    logc_derivatives = []
    for variable in coords:
        derivative = (s.I*(s.diff(theta, variable)-s.diff(phi, variable))
                      +3*eps*s.diff(B, variable)/B
                      -s.Rational(3, 2)*eps*(s.diff(D, variable)/D
                                             +s.diff(Dy, variable)/Dy))
        logc_derivatives.append(s.simplify(derivative.subs(centered)))
    phase_row = s.Matrix([[s.im(value) for value in logc_derivatives]])
    target_phase = s.Matrix([[0, 0, 0, 0, 0, 3*rho, 0, 0, 1, -1]])
    matrix_zero(phase_row-target_phase)
    dp = s.zeros(6, 10)
    for i in range(4):
        dp[i, i+4] = 1
    dp[4, 9] = 1
    dp[5, :] = phase_row
    exact_rank(dp, 6)
    fixed_leaf = s.zeros(10, 4)
    fixed_leaf[:4, :] = s.eye(4)
    matrix_zero(dp*fixed_leaf)
    exact_rank(fixed_leaf, 4)

    # Hessian of the actual coherent overlap at an arbitrary centered
    # point gives the whole section metric on this four-dimensional leaf.
    same_point = dict(zip(y, x))
    Lx = [3*eps*s.diff(B, variable)/B
          -s.Rational(3, 2)*eps*s.diff(D, variable)/D for variable in x]
    Ly = [3*eps*s.diff(B, variable)/B
          -s.Rational(3, 2)*eps*s.diff(Dy, variable)/Dy for variable in y]
    leaf_metric = s.zeros(4)
    point = dict(zip(x, [rho, 0, 0, 0]))
    Dp = 1+eps*rho**2
    target_metric = s.diag(3/Dp**2, (3+9*rho**2)/Dp**2, 3/Dp, 3/Dp)
    for i in range(4):
        for j in range(4):
            mixed_log = 3*eps*(s.diff(B, x[i], y[j])/B
                               -s.diff(B, x[i])*s.diff(B, y[j])/B**2)
            actual = s.re((mixed_log+Lx[i]*Ly[j]).subs(same_point).subs(point))
            leaf_metric[i, j] = s.factor(actual)
            zero(actual-target_metric[i, j])
    zero(leaf_metric.det()-81*(1+3*rho**2)/Dp**6)
    exact_rank(leaf_metric, 4)
previous = finish_group("Restricted leaf from the actual pair overlap and section metric", previous)


# Local bracket-saturation ingredients: complex scalar multiplication is
# invertible off zero, and differentiating an intrinsic horizontal field
# along a horizontal sphere direction creates a radial component.
aa, bb, time = s.symbols("aa bb time", real=True)
zero((aa*s.eye(4)+bb*J4).det()-(aa**2+bb**2)**2)
normal = s.Matrix([1, 0, 0, 0])
horizontal = s.Matrix([0, 0, 1, 0])
curve = s.cos(time)*normal+s.sin(time)*horizontal
projected = (horizontal-horizontal.dot(curve)*curve
             -horizontal.dot(J4*curve)*(J4*curve))
matrix_zero(projected.subs(time, 0)-horizontal)
matrix_zero(projected.diff(time).subs(time, 0)+normal)
curve_J = s.cos(time)*normal+s.sin(time)*(J4*horizontal)
projected_Jcurve = (horizontal-horizontal.dot(curve_J)*curve_J
                    -horizontal.dot(J4*curve_J)*(J4*curve_J))
matrix_zero(projected_Jcurve.diff(time).subs(time, 0)-J4*normal)
previous = finish_group("Local horizontal-field saturation identities", previous)


print(f"Exact dual/restricted-response identities and ranks checked: {checked}")
for name, count in groups:
    print(f"{name}: {count}")
print("The actual mixed product has four complex metric directions; its whole return is not the relative Hom-line return.")
print("Fixing the anchor section and overlap phase leaves a rank-four section response with the full signed base metric.")
print("Finite checks establish the stated explicit identities, not admission, global selection, or identification with the full T_K.")
