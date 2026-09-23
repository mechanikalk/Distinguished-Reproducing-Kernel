"""Independent numerical checks of the root-compatibility derivation.

These checks verify formulas, not a statement about arithmetic zero locations.
Requires mpmath and numpy.
"""

import math
import mpmath as mp
import numpy as np


mp.mp.dps = 45
J = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], dtype=complex)
H = np.diag([1, 1, -1])
P = np.array([[1, 0, 1], [1, 0, -1], [0, np.sqrt(2), 0]]) / np.sqrt(2)
rng = np.random.default_rng(20260908)
errors = {}


def record(name, error, bound):
    error = float(abs(error))
    errors[name] = max(errors.get(name, 0.0), error)
    assert error < bound, (name, error, bound)


def section_moment(p, q):
    if p != q:
        return 0
    degree = sum(p)
    return math.factorial(p[0]) * math.factorial(p[1]) * math.factorial(3 - degree) / 6


for b, omega in [(0.0, 0.7), (0.2, 0.7), (-0.35, 1.1)]:
    for t in [-0.8, 0.3, 1.1]:
        c, d = np.cosh(b * t), np.sinh(b * t)
        e = np.exp(1j * omega * t)
        W = np.diag([np.exp((b + 1j * omega) * t),
                     np.exp((-b + 1j * omega) * t), np.exp(-2j * omega * t)])
        g = np.array([[e * c, 0, e * d], [0, e ** -2, 0], [e * d, 0, e * c]])
        record("frame", np.linalg.norm(P.conj().T @ W @ P - g), 1e-13)
        record("determinant_one", np.linalg.det(g) - 1, 1e-13)
        record("reciprocal_form", np.linalg.norm(W.conj().T @ J @ W - J), 1e-13)
        record("ball_form", np.linalg.norm(g.conj().T @ H @ g - H), 1e-13)
        section_norm = sum(abs(e ** 3 * math.comb(3, k) * c ** (3-k) * d ** k) ** 2
                           * section_moment((k, 0), (k, 0)) for k in range(4))
        record("section_norm", section_norm - np.cosh(2*b*t) ** 3, 1e-12)
        record("linear_section_norm", abs(e*c)**2+abs(e*d)**2-np.cosh(2*b*t), 1e-12)
        origin = (np.vdot(g[:, 2], g[:, 2])) ** 3 - 1
        record("compact_origin_defect", origin - (np.cosh(2*b*t) ** 3 - 1), 1e-12)

        def transform(z):
            v = g @ np.r_[z, 1]
            return v[:2] / v[2], v[2]

        for _ in range(8):
            z = (rng.normal(size=2) + 1j * rng.normal(size=2)) * 0.13
            w = (rng.normal(size=2) + 1j * rng.normal(size=2)) * 0.13
            fz, jz = transform(z)
            fw, jw = transform(w)
            kminus = (1 - np.dot(z, w.conj())) ** -3
            transported = (1 - np.dot(fz, fw.conj())) ** -3 / (jz * jw.conjugate()) ** 3
            record("ball_kernel_covariance", transported - kminus, 1e-12)
            B = np.vdot(g @ np.r_[w, 1], g @ np.r_[z, 1])
            pulled_plus = (jz * jw.conjugate()) ** 3 * (1 + np.dot(fz, fw.conj())) ** 3
            record("compact_pullback", pulled_plus - B ** 3, 1e-12)
            if b == 0:
                record("compact_covariance_on_line", pulled_plus - (1 + np.dot(z, w.conj())) ** 3, 1e-12)
            # Complex derivatives from symmetric finite differences.
            h = 1e-6
            jac = np.column_stack([(transform(z + h*np.eye(2)[k])[0]
                                    - transform(z - h*np.eye(2)[k])[0]) / (2*h)
                                   for k in range(2)])
            record("complex_jacobian", np.linalg.det(jac) - jz ** -3, 1e-9)


for m in range(4):
    for p in range(m + 1):
        q = m - p
        # Angular beta integral and radial integration are separate from
        # the factorial formula used in the manuscript.
        angular = mp.quad(lambda u: u**p * (1-u)**q, [0, 1])
        radial = mp.quad(lambda x: x**(m+1)/(1+x)**6, [0, 1, mp.inf])
        moment = 20 * angular * radial
        record("compact_moments", moment - section_moment((p, q), (p, q)), 1e-14)

record("linear_constant_moment", 6*mp.quad(lambda x: x/(1+x)**4, [0, 1, mp.inf])-1, 1e-35)
record("linear_coordinate_moment", 3*mp.quad(lambda x: x*x/(1+x)**4, [0, 1, mp.inf])-1, 1e-35)


for s in [mp.mpc('0.5', '0.4'), mp.mpc('0.65', '0.8'), mp.mpc('0.3', '1.2')]:
    nu = 2*s - 2

    def F(x):
        return mp.hyp2f1(-nu, nu+2, 2, x/(1+x))

    # Integrate in the original unbounded x coordinate. The closed form
    # uses a transformed beta integral and Gauss summation.
    integral = 20 * mp.quad(lambda x: x*F(x)/(1+x)**6, [0, 1, 4, 20, mp.inf])
    closed = 720/(mp.gamma(6+nu)*mp.gamma(4-nu))
    record("radial_return_gamma", (integral-closed)/closed, 1e-30)
    record("radial_origin_derivative", mp.diff(F, 0) + 2*s*(s-1), 1e-35)
    for x in [mp.mpf('0.2'), mp.mpf('1.3'), mp.mpf('8')]:
        L = x*(1+x)**2*mp.diff(F, x, 2)+(1+x)*(2+x)*mp.diff(F, x)
        record("radial_ode", (-L - nu*(nu+2)*F(x))/(1+abs(F(x))), 1e-33)
    A = 1/(mp.gamma(-nu)*mp.gamma(nu+2))
    x = mp.mpf('1e12')
    record("boundary_derivative_asymptotic", x*mp.diff(F, x)/A-1, 1e-8)
    energy_ratio = (x*x/(1+x))*abs(mp.diff(F, x))**2/(abs(A)**2/x)
    record("energy_tail_asymptotic", energy_ratio-1, 1e-8)
    print(f"s={mp.nstr(s, 5)}: radial return={mp.nstr(closed, 12)}")


# Angular invariance and section weights use the same lift, not a
# separately assigned action on a root label.
omega, t = 0.7, 0.4
z = np.array([0.2+0.1j, -0.1+0.3j])
rotated = np.array([z[0], np.exp(-3j*omega*t)*z[1]])
record("radial_rotation", np.vdot(rotated, rotated)-np.vdot(z, z), 1e-14)
for p2 in range(4):
    actual = np.exp(3j*omega*t)*rotated[1]**p2/z[1]**p2
    record("section_weight", actual-np.exp(3j*omega*(1-p2)*t), 1e-13)

print("All checks passed. Maximum errors:")
for name, value in errors.items():
    print(f"  {name}: {value:.3e}")
