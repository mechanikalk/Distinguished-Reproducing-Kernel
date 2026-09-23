"""Numerical checks for the explicit compact tensor-response map.

All measures, coefficients, and test states are specified geometrically.
No arithmetic zero locations are used. Finite checks accompany, rather
than replace, the infinite-dimensional proofs in the manuscript.
"""

from math import ceil, comb, factorial, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def indices(degree):
    return [(a, m-a) for m in range(degree+1) for a in range(m+1)]


def ball_coefficient(alpha):
    a, b = alpha
    return factorial(a+b+2)/(2*factorial(a)*factorial(b))


def compact_coefficient(alpha, degree):
    a, b = alpha
    return factorial(degree)/(factorial(a)*factorial(b)*factorial(degree-a-b))


def assignment(m):
    return 3*ceil(m/3)


def scale(m):
    d = assignment(m)
    return sqrt(2*factorial(d)/(factorial(d-m)*factorial(m+2)))


def check(name, actual, expected, tolerance=3e-11):
    error = np.linalg.norm(np.asarray(actual)-np.asarray(expected))
    assert error <= tolerance*(1+np.linalg.norm(expected)), (name, error)
    return error


def check_moments():
    points, weights = leggauss(64)
    x, w = (points+1)/2, weights/2
    max_relative = 0.0
    for a, b in indices(12):
        m = a+b
        d = assignment(m)
        angular = np.dot(w, x**a*(1-x)**b)
        ball = 2*np.dot(w, x**(m+1))*angular
        compact = (d+1)*(d+2)*np.dot(w, x**(m+1)*(1-x)**(d-m))*angular
        expected_ball = 1/ball_coefficient((a, b))
        expected_compact = 1/compact_coefficient((a, b), d)
        check("ball moment", ball/expected_ball, 1)
        check("compact moment", compact/expected_compact, 1)
        max_relative = max(max_relative, abs(ball/expected_ball-1),
                           abs(compact/expected_compact-1))
    print(f"Quadrature moments through degree 12: max relative error {max_relative:.3e}")


def check_maps():
    rng = np.random.default_rng(20260908)
    alpha = indices(18)
    source = np.array([ball_coefficient(a) for a in alpha])
    target = np.array([compact_coefficient(a, assignment(sum(a))) for a in alpha])
    factors = np.array([scale(sum(a)) for a in alpha])
    check("measure-fixed factors", factors**2, target/source)
    check("orthonormal matrix", factors*np.sqrt(source/target), np.ones(len(alpha)))
    samples = (rng.normal(size=(8, len(alpha)))+1j*rng.normal(size=(8, len(alpha))))
    images = samples*factors
    source_gram = (samples/source)@samples.conj().T
    target_gram = (images/target)@images.conj().T
    error = check("full polynomial Gram", source_gram, target_gram)
    check("coefficient recovery", images/factors, samples)
    # These nine nonconstant modes join the grade-zero constant. No
    # degree-four state is admitted by a fixed cubic target alone.
    finite = [a for a in alpha if sum(a) <= 3]
    assert len(finite) == 10
    finite_factors = [sqrt(compact_coefficient(a, 3)/ball_coefficient(a)) for a in finite]
    raw_det = np.prod(finite_factors)
    check("raw finite determinant", raw_det, 1/(200*sqrt(2)))
    check("positive monomial-frame determinant", np.prod(
        [f*sqrt(ball_coefficient(a)/compact_coefficient(a, 3))
         for a, f in zip(finite, finite_factors)]), 1)
    check("discarded finite-grade norm", 1/ball_coefficient((4, 0)), 1/15)
    # Explicit ambient projections: the torus selects alpha-beta.
    for a, b, expected in [((0, 0), (1, 0), 0),
                           ((1, 0), (1, 0), 1/3),
                           ((2, 0), (1, 0), 1/2)]:
        gamma = tuple(x-y for x, y in zip(a, b))
        coefficient = (ball_coefficient(gamma)/ball_coefficient(a)
                       if min(gamma) >= 0 else 0)
        check("ambient reproducing integral", coefficient, expected)
    print(f"Faithful map: {len(alpha)} modes, max Gram error {error:.3e}; cubic rank 10")


def ball_phi(z, t):
    c, s = np.cosh(t), np.sinh(t)
    j = s*z[0]+c
    return np.array([(c*z[0]+s)/j, z[1]/j]), j


def check_kernels_and_transport():
    z = np.array([0.13+0.07j, -0.08+0.04j])
    w = np.array([-0.1+0.05j, 0.17-0.02j])
    polar = np.array([0.2-0.03j, 0.06+0.08j])
    negative_continued = (1-np.dot(1j*z, 1j*polar))**-3
    positive_polar = (1+np.dot(z, polar))**3
    check("polarized reciprocal duality", negative_continued*positive_polar, 1)
    check("real-form rotation unchanged", np.dot(1j*z, (1j*w).conj()), np.dot(z, w.conj()))
    gram = 0j
    for alpha in indices(35):
        a, b = alpha
        source_a = ball_coefficient(alpha)
        target_a = compact_coefficient(alpha, assignment(a+b))
        left = scale(a+b)*source_a*np.conj(w[0])**a*np.conj(w[1])**b
        right = scale(a+b)*source_a*np.conj(z[0])**a*np.conj(z[1])**b
        gram += left*np.conj(right)/target_a
    check("transported kernel Gram", gram, (1-np.dot(z, w.conj()))**-3)
    J = np.diag([1, 1, -1])
    for t in [-0.6, 0.0, 0.45, 0.8]:
        c, s = np.cosh(t), np.sinh(t)
        g = np.array([[c, 0, s], [0, 1, 0], [s, 0, c]])
        check("hyperbolic determinant", np.linalg.det(g), 1)
        check("hyperbolic Hermitian form", g.T@J@g, J)
        k = np.array([[np.cos(t), 0, 1j*np.sin(t)], [0, 1, 0],
                      [1j*np.sin(t), 0, np.cos(t)]])
        check("compact determinant", np.linalg.det(k), 1)
        check("compact Hermitian form", k.conj().T@k, np.eye(3))
        pz, jz = ball_phi(z, t)
        pw, jw = ball_phi(w, t)
        check("endpoint kernel covariance", (1-np.dot(pz, pw.conj()))**-3/
              (jz**3*np.conj(jw)**3), (1-np.dot(z, w.conj()))**-3)
        jac = np.array([[1/jz**2, 0], [-s*z[1]/jz**2, 1/jz]])
        check("holomorphic Jacobian", np.linalg.det(jac), jz**-3)
        phi2, j2 = ball_phi(pz, -t)
        check("node inverse", phi2, z)
        check("endpoint inverse", jz*j2, 1)
        q, qp = 1-z[0], 1-pz[0]
        cayley = np.array([(1+z[0])/q, z[1]/q])
        cayley_evolved = np.array([(1+pz[0])/qp, pz[1]/qp])
        check("Cayley dilation", cayley_evolved,
              cayley*np.array([np.exp(2*t), np.exp(t)]))
        check("Cayley endpoint conjugation", q**3/(jz**3*qp**3), np.exp(3*t))
        height = cayley[0].real-abs(cayley[1])**2
        height_evolved = cayley_evolved[0].real-abs(cayley_evolved[1])**2
        assert height > 0
        check("fundamental-domain height scaling", height_evolved, np.exp(2*t)*height)
        cayley_jac = np.array([[2/q**2, 0], [z[1]/q**2, 1/q]])
        check("Cayley complex Jacobian", np.linalg.det(cayley_jac), 2/q**3)
        # Exact geometric orbit U(t)1, tested with a controlled degree cutoff.
        norm = sum(comb(m+2, 2)*np.tanh(t)**(2*m)/np.cosh(t)**6 for m in range(201))
        check("boosted constant norm", norm, 1)
    print("Polarized kernels, coherent Grams, lift determinants, endpoint covariance, and Cayley dilation passed")


def check_generator():
    alpha = indices(15)
    lookup = {a: i for i, a in enumerate(alpha)}
    L = np.zeros((len(alpha), len(alpha)))
    for j, (a, b) in enumerate(alpha):
        m = a+b
        if a:
            L[lookup[(a-1, b)], j] = sqrt(a*(m+2))
        if m < 15:
            L[lookup[(a+1, b)], j] = -sqrt((a+1)*(m+3))
    check("finite generator compression skew adjoint", L.T, -L)
    check("vacuum derivative", L[lookup[(1, 0)], lookup[(0, 0)]], -sqrt(3))
    # Native compact action on O(0) is zero, so it is not this operator.
    assert L[lookup[(1, 0)], lookup[(0, 0)]] != 0
    z = np.array([0.11+0.03j, 0.07-0.09j])
    for a, b in [(0, 0), (2, 1), (1, 4)]:
        epsilon = 1e-5
        def orbit(t):
            point, j = ball_phi(z, t)
            return j**-3*point[0]**a*point[1]**b
        derivative = (orbit(epsilon)-orbit(-epsilon))/(2*epsilon)
        exact = (a*z[0]**(a-1)*z[1]**b if a else 0)-(a+b+3)*z[0]**(a+1)*z[1]**b
        check("generator finite difference", derivative, exact, tolerance=2e-8)
    print("Generator ladder coefficients, skew symmetry, and native-action mismatch passed")


if __name__ == "__main__":
    check_moments()
    check_maps()
    check_kernels_and_transport()
    check_generator()
    print("All dual-map checks passed. No arithmetic roots or fitted weights were used.")
