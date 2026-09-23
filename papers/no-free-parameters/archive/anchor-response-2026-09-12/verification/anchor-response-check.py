#!/usr/bin/env python3
"""Exact local checks for the carried-anchor response packet.

Both signed branches are checked in their regular canonical pair chart
w=0, z=(rho,0), with rho>0 and 1+eps*rho**2>0.  The real metric is
g=4 Re h, and the Hilbert inner product is linear in its first argument.
The curvature tensor is differentiated from the metric, independently of
the Jacobi formula.  These finite/local checks do not select an admitted
state domain or establish the complete joint fixed-point datum.
"""
import sympy as s

checked = 0
groups = {}
group = ""


def zero(expression):
    global checked
    remainder = s.simplify(expression)
    if remainder != 0:
        remainder = s.factor(s.simplify(s.expand_complex(remainder)))
    assert remainder == 0, (group, remainder)
    checked += 1
    groups[group] = groups.get(group, 0) + 1


def rank(matrix, expected):
    global checked
    actual = matrix.rank()
    assert actual == expected, (group, actual, expected)
    checked += 1
    groups[group] = groups.get(group, 0) + 1


x = s.Matrix(s.symbols("x1 y1 x2 y2", real=True))
y = s.Matrix(s.symbols("v1 w1 v2 w2", real=True))
theta, phi = s.symbols("theta phi", real=True)
rho = s.symbols("rho", positive=True)
z = s.Matrix([x[0]+s.I*x[1], x[2]+s.I*x[3]])
w = s.Matrix([y[0]+s.I*y[1], y[2]+s.I*y[3]])
J = s.diag(s.Matrix([[0, -1], [1, 0]]),
           s.Matrix([[0, -1], [1, 0]]))
variables = list(x)+[theta]+list(y)+[phi]
point = dict(zip(x, [rho, 0, 0, 0]))
point.update(dict(zip(y, [0, 0, 0, 0])))
point.update({theta: 0, phi: 0})
eta = s.Matrix(s.symbols("a1 b1 a2 b2", real=True))
anchor_phase, energy, relative_phase, twist, h1, h2 = s.symbols(
    "anchor_phase energy relative_phase twist h1 h2", real=True)
packet = list(eta)+[anchor_phase, energy, relative_phase, twist, h1, h2]
u = s.Matrix(s.symbols("u1 u2"))


def complex_vector(v):
    return s.Matrix([v[0]+s.I*v[1], v[2]+s.I*v[3]])


for eps in (-1, 1):
    D = 1+eps*rho**2
    Dz, Dw = 1+eps*x.dot(x), 1+eps*y.dot(y)
    xi = s.Matrix([D*eta[0]+D*energy/(3*rho),
                   (1-eps*rho**2)*eta[1]+rho*twist,
                   eta[2]+2*rho*h1, eta[3]+2*rho*h2])
    tau = anchor_phase+relative_phase-3*rho*eta[1]
    state_tangent = xi.col_join(s.Matrix([tau])).col_join(eta).col_join(
        s.Matrix([anchor_phase]))
    reconstruction = state_tangent.jacobian(packet)

    group = "actual overlap and full response packet"
    # Differentiate the actual signed overlap, including both scalar phases.
    actual = (s.exp(s.I*(theta-phi))
              * (1+eps*(w.T*z.conjugate())[0])**(3*eps)
              * Dz**(-s.Rational(3, 2)*eps)
              * Dw**(-s.Rational(3, 2)*eps))
    log_differential = s.Matrix([
        s.factor((s.diff(actual, v)/actual).subs(point)) for v in variables])
    actual_packet_differential = (log_differential.T*state_tangent)[0]
    zero(s.re(actual_packet_differential)+energy)
    zero(s.im(actual_packet_differential)-relative_phase)
    rank(reconstruction, 10)
    zero(reconstruction.det()**2-16*D**2*rho**4/9)
    # These coordinates reconstruct the full tangent, not just the overlap.
    xx = s.Matrix(s.symbols("X1 Y1 X2 Y2", real=True))
    tt, ss = s.symbols("T S", real=True)
    inverse_packet = list(eta)+[ss,
        3*rho*(xx[0]/D-eta[0]), tt-ss+3*rho*eta[1],
        (xx[1]-(1-eps*rho**2)*eta[1])/rho,
        (xx[2]-eta[2])/(2*rho), (xx[3]-eta[3])/(2*rho)]
    inverse_substitution = dict(zip(packet, inverse_packet))
    expected_tangent = xx.col_join(s.Matrix([tt])).col_join(eta).col_join(
        s.Matrix([ss]))
    for residual in state_tangent.subs(inverse_substitution,
                                       simultaneous=True)-expected_tangent:
        zero(residual)

    group = "connection and Hilbert metric reconstruction"
    alpha_a = tau-3*rho*xi[1]/D
    target_alpha = (anchor_phase+relative_phase-6*rho*eta[1]/D
                    -3*rho**2*twist/D)
    zero(alpha_a-target_alpha)
    g_z = s.diag(4/D**2, 4/D**2, 4/D, 4/D)
    g_w = 4*s.eye(4)
    Az = s.Matrix([0, 3*rho/D, 0, 0])
    alpha_z = (-Az).col_join(s.Matrix([1]))
    Gz = alpha_z*alpha_z.T+s.diag(s.Rational(3, 4)*g_z, s.zeros(1))
    Gw = s.diag(3, 3, 3, 3, 1)
    Gpair = s.diag(Gz, Gw)
    norm_from_sections = (state_tangent.T*Gpair*state_tangent)[0]
    norm_from_packet = (target_alpha**2+anchor_phase**2
        +3*((eta[0]+energy/(3*rho))**2
             +((1-eps*rho**2)*eta[1]+rho*twist)**2/D**2
             +((eta[2]+2*rho*h1)**2+(eta[3]+2*rho*h2)**2)/D
             +eta.dot(eta)))
    zero(norm_from_sections-norm_from_packet)
    pulled_metric = reconstruction.T*Gpair*reconstruction
    # Hessian equality tests every independent quadratic coefficient.
    packet_metric = s.hessian(norm_from_packet, packet)/2
    for i in range(10):
        for j in range(i, 10):
            zero(pulled_metric[i, j]-packet_metric[i, j])
    zero(pulled_metric.det()-11664*rho**4/D**4)

    group = "Jacobi coefficients and canonical anchor lift"
    E = s.Rational(3, 2)*eps*s.log(D)
    zero(s.diff(E, rho)-3*rho/D)
    radial_derivative = lambda f: s.factor(D*s.diff(f, rho)/2)
    zero(radial_derivative(E)*2/(3*rho)-1)
    C, S = (1-eps*rho**2)/D, 2*rho/D
    Cquarter, Squarter = D**(-s.Rational(1, 2)), 2*rho/s.sqrt(D)
    # Avoid expand_complex of sqrt(D): D is positive on each stated chart.
    for cc, ss, curvature in ((C, S, eps), (Cquarter, Squarter, s.Rational(eps, 4))):
        curvature = s.Rational(curvature)
        for remainder in (radial_derivative(cc)+curvature*ss,
                          radial_derivative(ss)-cc,
                          radial_derivative(radial_derivative(cc))+curvature*cc,
                          radial_derivative(radial_derivative(ss))+curvature*ss):
            zero(s.factor(remainder))
        zero(cc.subs(rho, 0)-1)
        zero(ss.subs(rho, 0))
        zero(radial_derivative(cc).subs(rho, 0))
        zero(radial_derivative(ss).subs(rho, 0)-1)
    # Endpoint parallel frames have coordinate lengths D/2 in the complex
    # radial line and sqrt(D)/2 in its complex orthogonal complement.
    zero(D*C-(1-eps*rho**2))
    zero(D*S/2-rho)
    zero(s.factor(s.sqrt(D)*Cquarter)-1)
    zero(s.factor(s.sqrt(D)*Squarter)-2*rho)
    zero(D/2*2/(3*rho)-D/(3*rho))
    eta_complex = complex_vector(eta)
    z0 = s.Matrix([rho, 0])
    Veta = eta_complex+eps*z0*(z0.T*eta_complex.conjugate())[0]
    xi_anchor = xi.subs({energy: 0, twist: 0, h1: 0, h2: 0})
    for residual in complex_vector(xi_anchor)-Veta:
        zero(residual)

    group = "direct coherent-section generator"
    ell = (u.T*z.conjugate())[0]
    kernel = (1+eps*ell)**(3*eps)
    normalization = Dz**(-s.Rational(3, 2)*eps)
    section = kernel*normalization
    centered_section = section.subs(point)
    geometric_derivative = sum(s.diff(section, x[j]).subs(point)*xi_anchor[j]
                               for j in range(4))
    geometric_derivative += s.I*(-3*rho*eta[1])*centered_section
    euler = lambda f: sum(u[j]*s.diff(f, u[j]) for j in range(2))
    inner_u_eta = (u.T*eta_complex.conjugate())[0]
    L = lambda f: (-sum(eta_complex[j]*s.diff(f, u[j]) for j in range(2))
                   +inner_u_eta*(3*f-eps*euler(f)))
    # Divide by the nonzero diagonal normalization before simplifying.
    # This checks the full holomorphic u-dependence, not sampled sections.
    generator_residual = s.factor((geometric_derivative-L(centered_section))
                                  /normalization.subs(point))
    zero(generator_residual)

    group = "section-generator commutator"
    zeta = s.Matrix(s.symbols("c1 d1 c2 d2", real=True))
    zeta_complex = complex_vector(zeta)
    inner_u_zeta = (u.T*zeta_complex.conjugate())[0]
    Lzeta = lambda f: (-sum(zeta_complex[j]*s.diff(f, u[j]) for j in range(2))
                       +inner_u_zeta*(3*f-eps*euler(f)))
    a = (eta_complex.T*zeta_complex.conjugate())[0]
    B = eps*(eta_complex*zeta_complex.conjugate().T
              -zeta_complex*eta_complex.conjugate().T
              +(a-s.conjugate(a))*s.eye(2))
    target = lambda f: sum((B*u)[j]*s.diff(f, u[j]) for j in range(2)) \
                       -3*(a-s.conjugate(a))*f
    # First-order operators are determined by 1,u1,u2.  Further monomials
    # independently exercise mixed and higher-degree polynomial action.
    for degree in range(5):
        for power in range(degree+1):
            f = u[0]**power*u[1]**(degree-power)
            zero(s.expand(L(Lzeta(f))-Lzeta(L(f))-target(f)))
    for residual in B+B.conjugate().T:
        zero(residual)

    group = "metric-derived curvature tensor"
    # Differentiate the actual real metric twice at the origin.  Its first
    # derivatives vanish there, so the quadratic Christoffel term vanishes.
    metric = 4*(s.eye(4)/Dz
                 -eps*(x*x.T+(J*x)*(J*x).T)/Dz**2)
    origin = dict(zip(x, [0, 0, 0, 0]))
    first = {}
    second = {}
    for i in range(4):
        for j in range(i, 4):
            for k in range(4):
                first[i, j, k] = s.diff(metric[i, j], x[k]).subs(origin)
                zero(first[i, j, k])
                for l in range(k, 4):
                    value = s.diff(metric[i, j], x[k], x[l]).subs(origin)
                    for ii, jj in ((i, j), (j, i)):
                        for kk, ll in ((k, l), (l, k)):
                            second[ii, jj, kk, ll] = value
    # d_i Gamma^l_jk = (g_jl,ki + g_kl,ji - g_jk,li)/8 at 0.
    def dgamma(l, j, k, i):
        return (second[j, l, k, i]+second[k, l, j, i]
                -second[j, k, l, i])/8

    curvature = {(l, k, i, j): dgamma(l, j, k, i)-dgamma(l, i, k, j)
                 for l in range(4) for k in range(4)
                 for i in range(4) for j in range(4)}
    dot = lambda aa, bb: 4*aa.dot(bb)
    def curvature_target(X, Y, Z):
        return s.Rational(eps, 4)*(dot(Y, Z)*X-dot(X, Z)*Y
            +dot(J*Y, Z)*J*X-dot(J*X, Z)*J*Y+2*dot(X, J*Y)*J*Z)

    basis = [s.eye(4)[:, j] for j in range(4)]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                target_vector = curvature_target(basis[i], basis[j], basis[k])
                for l in range(4):
                    zero(curvature[l, k, i, j]-target_vector[l])

    group = "anchor curvature brackets and rank"
    def R(X, Y, Z):
        return s.Matrix([sum(curvature[l, k, i, j]*X[i]*Y[j]*Z[k]
                              for i in range(4) for j in range(4)
                              for k in range(4)) for l in range(4)])

    # Independently derive F=dA from A=3 Im(bar z dz)/D at the origin.
    connection = 3*J*x/Dz
    F = s.Matrix(4, 4, lambda i, j:
                 (s.diff(connection[j], x[i])-s.diff(connection[i], x[j])).subs(origin))
    n, Jn, h, Jh = [vector/2 for vector in basis]
    anchor_pairs = [(n, Jn), (h, Jh), (n, h), (n, Jh)]
    targets = [(s.Rational(3, 2), eps*Jn),
               (s.Rational(3, 2), s.Rational(eps, 2)*Jn),
               (0, s.Rational(eps, 4)*h),
               (0, s.Rational(eps, 4)*Jh)]
    rows = []
    for (X, Y), (expected_phase, expected_direction) in zip(anchor_pairs, targets):
        phase_curvature = (X.T*F*Y)[0]
        direction_curvature = -R(X, Y, n)
        zero(phase_curvature-expected_phase)
        for residual in direction_curvature-expected_direction:
            zero(residual)
        zero(dot(n, direction_curvature))
        rows.append([phase_curvature, dot(Jn, direction_curvature),
                     dot(h, direction_curvature), dot(Jh, direction_curvature)])
    bracket_matrix = s.Matrix(rows)
    rank(bracket_matrix, 4)
    zero(bracket_matrix.det()+s.Rational(3*eps, 64))
    # Four independent anchor directions plus these four vertical brackets
    # span the fixed-complex-overlap tangent (dimension eight).
    rank(s.diag(s.eye(4), bracket_matrix), 8)

print(f"Exact carried-anchor response identities and ranks checked: {checked}")
for name, count in groups.items():
    print(f"  {name}: {count}")
print("Both endpoints and scalar phases are retained in the invertible ten-coordinate packet.")
print("The actual overlap differential returns the stated contrast and relative-phase rates.")
print("The connection and every independent Hilbert metric coefficient reconstruct exactly.")
print("Jacobi coefficients solve their stated ODEs and reproduce the canonical isometry lift.")
print("Direct signed-kernel differentiation gives the stated coherent-section anchor generator.")
print("Its commutator agrees on all monomials through total degree four.")
print("Every origin curvature component is independently differentiated from the actual metric.")
print("Four anchor-curvature brackets span the four remaining directions at fixed complex overlap.")
print("These local identities neither select an admitted domain nor establish the full joint datum.")
