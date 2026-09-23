"""Kernel-derived scalar Casimir transport; not an arithmetic classifier.

The formulas and domain statements are proved in the accompanying note.
Quadrature here is a regression check, not a positivity certificate.
"""

from functools import lru_cache

import numpy as np


@lru_cache(maxsize=16)
def legendre_rule(order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    nodes.setflags(write=False)
    weights.setflags(write=False)
    return nodes, weights


def boundary_factor(z, omega):
    z, omega = np.asarray(z, complex), np.asarray(omega, complex)
    if z.shape != (2,) or omega.shape != (2,):
        raise ValueError("Use two complex coordinates.")
    x = float(np.vdot(z, z).real)
    if x >= 1 or not np.isclose(np.vdot(omega, omega), 1):
        raise ValueError("z must be inside the ball and omega on its boundary.")
    return (1-x)/abs(1-np.vdot(omega, z))**2


def log_boundary_derivatives(z, omega):
    """Return inverse metric coefficients and Wirtinger derivatives of log P."""
    boundary_factor(z, omega)
    z, omega = np.asarray(z, complex), np.asarray(omega, complex)
    b = 1-float(np.vdot(z, z).real)
    u = 1-np.vdot(omega, z)
    inverse = b*(np.eye(2)-np.outer(z, z.conj()))
    first = -z.conj()/b+omega.conj()/u
    second = -np.eye(2)/b-np.outer(z.conj(), z)/b**2
    return inverse, first, second


def radial_transport(h, r, support=None, order=256):
    """Compute P h(r) from the exact one-dimensional boundary integral.

    support is a quadrature optimization only: h must vanish outside it.
    No cutoff is applied to the output's radial tail.
    """
    if r < 0 or not np.isfinite(r):
        raise ValueError("The geodesic radius must be finite and nonnegative.")
    if support is not None and support <= 0:
        raise ValueError("The support radius must be positive.")
    if r == 0:
        return h(np.asarray(0.))
    limit = 2*r if support is None else min(2*r, support)
    nodes, weights = legendre_rule(order)
    angle = nodes*np.pi/2
    t = limit*np.sin(angle)
    jacobian = limit*np.cos(angle)*np.pi/2
    ratio = np.cosh(t/4)/np.cosh(r/2)
    # The analytic ratio is in [0, 1]; clipping removes endpoint roundoff only.
    kernel = np.arccos(np.clip(ratio, 0, 1))
    return np.dot(weights, kernel*h(t)*jacobian)/(2*np.pi*np.sinh(r/2)**2)


def boundary_average(h, r, order=128, angles=512):
    """Independent S^3 integration via its uniform complex-disk marginal."""
    nodes, weights = legendre_rule(order)
    v = (nodes+1)/2
    phase = np.arange(angles)*2*np.pi/angles
    omega1 = np.sqrt(v)[:, None]*np.exp(1j*phase)[None, :]
    a = np.tanh(r/2)
    p = (1-a*a)/abs(1-a*omega1)**2
    values = p*h(2*np.log(p))
    return np.dot(weights/2, np.mean(values, axis=1))


def radial_measure(r):
    """Exact w(x) dx/dr for x=tanh(r/2)^2 and w=x/(1-x)^3."""
    return np.sinh(r/2)**3*np.cosh(r/2)


def bump(t, radius=1.):
    t = np.asarray(t)
    u = 1-(t/radius)**2
    out = np.zeros_like(t, dtype=float)
    mask = u > 0
    out[mask] = np.exp(-1/u[mask])
    return out


def bump_second(t, radius=1.):
    t = np.asarray(t)
    u = 1-(t/radius)**2
    out = np.zeros_like(t, dtype=float)
    mask = u > 0
    tm, um = t[mask], u[mask]
    log_first = -2*tm/(radius**2*um**2)
    log_second = -2/(radius**2*um**2)-8*tm**2/(radius**4*um**3)
    out[mask] = np.exp(-1/um)*(log_first**2+log_second)
    return out


def compact_integral(h, radius=1., order=256):
    nodes, weights = legendre_rule(order)
    return radius*np.dot(weights, h(radius*nodes))


def hypergeometric_series(a, b, c, y, tolerance=1e-15):
    """Power series used only for |y|<0.8 in independent local checks."""
    if abs(y) >= .8:
        raise ValueError("This regression helper is restricted to |y|<0.8.")
    term, total = 1.+0j, 1.+0j
    for n in range(1, 10000):
        term *= (a+n-1)*(b+n-1)*y/((c+n-1)*n)
        total += term
        if abs(term) < tolerance*max(1., abs(total)):
            return total
    raise ArithmeticError("The local hypergeometric series did not converge.")


def signed_spherical(x, epsilon, s):
    if epsilon not in (-1, 1) or x < 0 or (epsilon == -1 and x >= 1):
        raise ValueError("Invalid signed radial coordinate.")
    nu = 2*s-2
    y = epsilon*x/(1+epsilon*x)
    return hypergeometric_series(-nu, nu+2, 2., y)
