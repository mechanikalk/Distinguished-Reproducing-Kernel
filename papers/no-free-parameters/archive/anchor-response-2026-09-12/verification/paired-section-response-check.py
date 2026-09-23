#!/usr/bin/env python3
"""Exact checks of the two-section candidate, with both endpoints varying.

Requires SymPy.  The Hilbert inner product is linear in its first argument:
<exp(i theta)e_z, exp(i phi)e_w> = exp(i(theta-phi)) K(w,z)/sqrt(Nz Nw).
The rank calculations use local coordinates for the immersed second section
and log-polar coordinates for its nonzero complex overlap.  They concern a
calculated candidate and its readouts, not intrinsic admission under C1--C7.
"""
import sympy as s

x = s.Matrix(s.symbols("x1 y1 x2 y2", real=True))
y = s.Matrix(s.symbols("v1 w1 v2 w2", real=True))
theta, phi = s.symbols("theta phi", real=True)
rho = s.symbols("rho", positive=True)
z = s.Matrix([x[0] + s.I*x[1], x[2] + s.I*x[3]])
w = s.Matrix([y[0] + s.I*y[1], y[2] + s.I*y[3]])
variables = list(x) + [theta] + list(y) + [phi]
J = s.diag(s.Matrix([[0, -1], [1, 0]]),
           s.Matrix([[0, -1], [1, 0]]))
dz = s.Matrix([[1, s.I, 0, 0], [0, 0, 1, s.I]])
point = dict(zip(x, [rho, 0, 0, 0]))
point.update(dict(zip(y, [0, 0, 0, 0])))
point.update({theta: 0, phi: 0})
checked = 0


def zero(expression):
    global checked
    remainder = s.factor(expression)
    assert remainder == 0, remainder
    checked += 1


def assert_rank(matrix, target):
    global checked
    assert matrix.rank() == target, (matrix, target)
    checked += 1


for eps in (-1, 1):
    D = 1 + eps*x.dot(x)
    Dy = 1 + eps*y.dot(y)
    Dp = 1 + eps*rho**2
    # B has the same order as the actual Hilbert overlap K(w,z).
    B = 1 + eps*(w.T*z.conjugate())[0]
    actual = (s.exp(s.I*(theta-phi)) * B**(3*eps)
              * D**(-s.Rational(3, 2)*eps)
              * Dy**(-s.Rational(3, 2)*eps))
    # Differentiate the actual overlap before evaluating the canonical pair.
    # Logarithmic derivatives avoid branch assumptions for fractional powers
    # during symbolic simplification; D and Dy are positive on either chart.
    logarithmic = []
    for variable in variables:
        logarithmic.append(s.factor((s.diff(actual, variable)/actual).subs(point)))
    target_real = s.Matrix([-3*rho/Dp, 0, 0, 0, 0,
                            3*rho, 0, 0, 0, 0])
    target_imag = s.Matrix([0, 0, 0, 0, 1,
                            0, 3*rho, 0, 0, -1])
    for i in range(10):
        zero(s.re(logarithmic[i]) - target_real[i])
        zero(s.im(logarithmic[i]) - target_imag[i])
    dTheta, dchi = -target_real.T, target_imag.T
    overlap_readout = dTheta.col_join(dchi)
    zero(overlap_readout[:, [0, 4]].det() - 3*rho/Dp)
    assert_rank(overlap_readout, 2)

    # Use the Hilbert metric independently verified by mixed reproducing-
    # overlap derivatives in section-state-response-check.py.
    def section_gram(real_point):
        zz = s.Matrix([real_point[0] + s.I*real_point[1],
                       real_point[2] + s.I*real_point[3]])
        dd = 1 + eps*real_point.dot(real_point)
        h = s.eye(2)/dd - eps*zz.conjugate()*zz.T/dd**2
        g = 4*s.re(dz.T*h*dz.conjugate())
        A = 3*(J*real_point)/dd
        alpha = (-A).col_join(s.Matrix([1]))
        return alpha*alpha.T + s.diag(s.Rational(3, 4)*g, s.zeros(1))

    Gz = section_gram(s.Matrix([rho, 0, 0, 0]))
    Gw = section_gram(s.zeros(4, 1))
    Gpair = s.diag(Gz, Gw)
    zero(Gz.det() - 81/Dp**6)
    zero(Gw.det() - 81)
    common_phase = s.Matrix([0, 0, 0, 0, 1, 0, 0, 0, 0, 1])
    for item in overlap_readout*common_phase:
        zero(item)
    zero((common_phase.T*Gpair*common_phase)[0] - 2)
    # q=(b,c): second-section local coordinates are valid because its Gram
    # determinant is positive; replacing c by (Theta,chi) is nonsingular.
    second_section_coordinates = s.zeros(5, 10)
    second_section_coordinates[:, 5:10] = s.eye(5)
    carried_readout = second_section_coordinates.col_join(overlap_readout)
    minor_columns = [5, 6, 7, 8, 9, 0, 4]
    zero(carried_readout[:, minor_columns].det() - 3*rho/Dp)
    assert_rank(carried_readout, 7)
    fiber_basis = s.zeros(10, 3)
    for j, coordinate in enumerate((1, 2, 3)):
        fiber_basis[coordinate, j] = 1
    for item in carried_readout*fiber_basis:
        zero(item)
    zero((fiber_basis.T*Gpair*fiber_basis).det()
         - 27*(1+3*rho**2)/Dp**4)

    # General two-endpoint geometry.  Here v=arg K(z,w) is the opposite
    # orientation to B.  Real/imaginary parts are rational and branch-free.
    Br, Bi = s.re(B).expand(), s.im(B).expand()
    modulus2 = Br**2 + Bi**2
    log_B_modulus_derivative = lambda v: (Br*s.diff(Br, v) + Bi*s.diff(Bi, v))/modulus2
    B_phase_derivative = lambda v: (Br*s.diff(Bi, v) - Bi*s.diff(Br, v))/modulus2
    dTz = s.Matrix([s.Rational(3, 2)*eps*s.diff(D, v)/D
                     - 3*eps*log_B_modulus_derivative(v) for v in x])
    dTw = s.Matrix([s.Rational(3, 2)*eps*s.diff(Dy, v)/Dy
                     - 3*eps*log_B_modulus_derivative(v) for v in y])
    dvz = s.Matrix([-3*eps*B_phase_derivative(v) for v in x])
    dvw = s.Matrix([-3*eps*B_phase_derivative(v) for v in y])
    Az, Aw = 3*J*x/D, 3*J*y/Dy
    pointed_z, pointed_w = Az-dvz, Aw+dvw
    for i in range(4):
        zero(pointed_z[i] - (-J.T*dTz)[i])
        zero(pointed_w[i] - (-J.T*dTw)[i])
    alpha_z = list(-Az) + [1] + [0]*5
    alpha_w = [0]*5 + list(-Aw) + [1]
    beta = s.Matrix(alpha_z) - s.Matrix(alpha_w)
    dchi_general = s.Matrix(list(-dvz) + [1] + list(-dvw) + [-1])
    pointed_difference = s.Matrix(list(-pointed_z)+[0]+list(pointed_w)+[0])
    for i in range(10):
        zero(beta[i] - dchi_general[i] - pointed_difference[i])
    Fz = s.Matrix(4, 4, lambda i, j: s.diff(Az[j], x[i])-s.diff(Az[i], x[j]))
    Fw = s.Matrix(4, 4, lambda i, j: s.diff(Aw[j], y[i])-s.diff(Aw[i], y[j]))
    target_curvature = s.diag(-Fz, s.zeros(1), Fw, s.zeros(1))
    # All 45 independent components include mixed endpoint directions.
    for i in range(10):
        for j in range(i+1, 10):
            zero(s.diff(beta[j], variables[i])-s.diff(beta[i], variables[j])
                 - target_curvature[i, j])

    # On the fixed-anchor, fixed-overlap fiber, the pulled-back coherent
    # connection equals minus the pointed phase connection.
    Apoint = 3*J*x/D
    A_at_point = Apoint.subs(point)
    fiber_connection = (s.Matrix(alpha_z).subs(point).T*fiber_basis).T
    for j, coordinate in enumerate((1, 2, 3)):
        zero(fiber_connection[j] + A_at_point[coordinate])

    # The Reeb vector field is geometric; its centered coordinate derivative
    # along the sphere is kappa J because d(kappa) vanishes there.
    r2 = x.dot(x)
    kappa = D/(3*r2)
    R = kappa*J*x
    zero(Apoint.dot(R)-1)
    derivative_R = R.jacobian(x)
    sphere_basis = s.zeros(4, 3)
    for j, coordinate in enumerate((1, 2, 3)):
        sphere_basis[coordinate, j] = 1
    kappap = Dp/(3*rho**2)
    for item in ((derivative_R.subs(point)-kappap*J)*sphere_basis):
        zero(item)
    F_at_point, R_at_point = Fz.subs(point), R.subs(point)
    for item in R_at_point.T*F_at_point*sphere_basis:
        zero(item)
    zero(A_at_point[1]*F_at_point[2, 3] - 18*rho/Dp**2)
    # Evaluate the actual coherent lift using the verified section Gram
    # matrix.  The geometric Reeb motion has both scalar and horizontal
    # coherent components; it is not pure scalar multiplication.
    section_Reeb = R_at_point.col_join(s.Matrix([0]))
    coherent_alpha = (-A_at_point).col_join(s.Matrix([1]))
    alpha_Reeb = (coherent_alpha.T*section_Reeb)[0]
    full_Reeb_norm2 = (section_Reeb.T*Gz*section_Reeb)[0]
    zero(alpha_Reeb + 1)
    zero(full_Reeb_norm2 - (1 + 1/(3*rho**2)))
    zero(full_Reeb_norm2-alpha_Reeb**2 - 1/(3*rho**2))
    # The complete contact horizontal is the x2,y2 plane at this pair.
    Q = kappap*J[2:4, 2:4]
    for item in Q**2 + kappap**2*s.eye(2):
        zero(item)
    period = 6*s.pi*rho**2/Dp
    zero(period*kappap - 2*s.pi)
    assert_rank(s.eye(2)[:, 0].row_join(Q*s.eye(2)[:, 0]), 2)
    zero(Q.det() - kappap**2)

    # A first-order invisible transverse displacement need not be invisible
    # at the next order.  This differentiates the actual signed overlap again.
    t = s.symbols("t", real=True)
    transverse_curve = {x[0]: rho, x[1]: 0, x[2]: t, x[3]: 0,
                        y[0]: 0, y[1]: 0, y[2]: 0, y[3]: 0,
                        theta: 0, phi: 0}
    c_curve = actual.subs(transverse_curve)
    log_c_prime = s.factor(s.diff(c_curve, t)/c_curve)
    zero(log_c_prime.subs(t, 0))
    zero(s.diff(log_c_prime, t).subs(t, 0) + 3/Dp)
    Theta_curve = s.Rational(3, 2)*eps*s.log(1+eps*(rho**2+t**2))
    zero(s.diff(Theta_curve, t, 2).subs(t, 0) - 3/Dp)


# Independently differentiate the actual centered kernel along the rotation
# of its coherent center.  The holomorphic variables u and their fixed
# conjugate-center coefficients are algebraic here; this proves the stated
# identity throughout the signed chart, not just at a sampled center.
u1, u2, center1, center2, scalar_ell = s.symbols("u1 u2 center1 center2 scalar_ell")
kap = s.symbols("kap", positive=True)
normalizer = s.symbols("normalizer", positive=True)
t = s.symbols("t", real=True)
ell = u1*center1+u2*center2


def euler(function):
    return u1*s.diff(function, u1)+u2*s.diff(function, u2)


for eps in (-1, 1):
    actual_section = (1+eps*ell)**(3*eps)/normalizer
    actual_rotated = (1+eps*s.exp(-s.I*kap*t)*ell)**(3*eps)/normalizer
    zero(s.diff(actual_rotated, t).subs(t, 0) + s.I*kap*euler(actual_section))
    # All compact weights, and the first eight negative weights, checked
    # against coefficients differentiated from the exact scalar kernel.
    # Finite checks support, but do not replace, the manuscript's argument
    # for every negative-branch homogeneous degree and its operator domain.
    degrees = range(4) if eps == 1 else range(8)
    for m in degrees:
        kernel_coefficient = s.diff((1+eps*scalar_ell)**(3*eps),
                                    scalar_ell, m).subs(scalar_ell, 0)/s.factorial(m)
        target_coefficient = s.binomial(3, m) if eps == 1 else s.binomial(m+2, 2)
        zero(kernel_coefficient-target_coefficient)
        homogeneous_section = kernel_coefficient*ell**m/normalizer
        zero(euler(homogeneous_section)-m*homogeneous_section)
        homogeneous_rotated = homogeneous_section*s.exp(-s.I*kap*m*t)
        zero(s.diff(homogeneous_rotated, t).subs(t, 0)
             + s.I*kap*euler(homogeneous_section))

# An annihilating polynomial of degree <=2 must vanish at each distinct
# eigenvalue.  Already weights 0,1,2 give an invertible evaluation matrix;
# include weight 3 to match the complete compact orbit's weight list.
evaluation = s.Matrix([[1, -s.I*kap*m, (-s.I*kap*m)**2] for m in range(4)])
zero(evaluation[:3, :].det()-2*s.I*kap**3)
assert_rank(evaluation, 3)

print(f"Exact paired-section response identities and ranks checked: {checked}")
print("Actual overlap derivatives include all ten endpoint and scalar-phase coordinates on both branches.")
print("The scalar overlap has rank two; the carried-anchor readout has rank seven and a three-dimensional fiber.")
print("The common phase is overlap-invisible but has squared Hilbert tangent norm two.")
print("Both endpoint pointed connections and all relative-curvature components agree.")
print("The fiber connection, geometric Reeb response, horizontal quadratic algebra and period agree.")
print("The actual coherent Reeb lift has a nonzero horizontal component of squared norm 1/(3 rho^2).")
print("Direct signed-kernel differentiation yields the section generator -i kappa N.")
print("All compact weights and eight negative weights agree; the first four already exclude a quadratic annihilator.")
print("An overlap-invisible first-order transverse displacement has the stated nonzero second response.")
print("These calculations neither select an admitted domain nor identify the geometric generator with the full operator's return generator.")
