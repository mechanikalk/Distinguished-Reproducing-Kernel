"""Independent analytic and numerical checks of the boundary intertwiner."""

import unittest

import numpy as np

from casimir_boundary_transport import (
    boundary_average, boundary_factor, bump, bump_second, compact_integral,
    hypergeometric_series, log_boundary_derivatives, radial_measure,
    radial_transport, signed_spherical,
)


class CasimirBoundaryTransportTests(unittest.TestCase):
    def test_boundary_factor_is_the_normalized_kernel_limit(self):
        z = np.array([.2+.3j, -.1+.15j])
        omega = np.array([1.+2j, 2.-1j])/np.sqrt(10)
        target = boundary_factor(z, omega)
        kzz = (1-np.vdot(z, z).real)**-3
        for delta in (1e-3, 1e-5, 1e-7):
            k = (1-(1-delta)*np.vdot(omega, z))**-3
            actual = abs(k)**(2/3)/kzz**(1/3)
            self.assertLess(abs(actual-target), 5*delta)

    def test_logarithmic_casimir_and_metric_norm(self):
        rng = np.random.default_rng(41)
        for _ in range(24):
            z = rng.normal(size=2)+1j*rng.normal(size=2)
            z *= rng.uniform(.05, .9)/np.linalg.norm(z)
            omega = rng.normal(size=2)+1j*rng.normal(size=2)
            omega /= np.linalg.norm(omega)
            inverse, first, second = log_boundary_derivatives(z, omega)
            np.testing.assert_allclose(np.sum(inverse*second), -2, atol=2e-13)
            np.testing.assert_allclose(
                np.sum(inverse*np.outer(first, first.conj())), 1, atol=2e-13)

    def test_chain_rule_gives_the_centered_scale_operator(self):
        # Arbitrary independent values of h, h', h'' at t=2B.
        z = np.array([.2+.1j, -.4+.2j])
        omega = np.array([1., 1j])/np.sqrt(2)
        inverse, first, second = log_boundary_derivatives(z, omega)
        p = boundary_factor(z, omega)
        h, dh, ddh = .3+.8j, -.4+.2j, 1.7-.3j
        hessian = p*((h+4*dh+4*ddh)*np.outer(first, first.conj())
                     +(h+2*dh)*second)
        np.testing.assert_allclose(np.sum(inverse*hessian), p*(4*ddh-h), atol=1e-13)

    def test_radial_formula_matches_independent_boundary_quadrature(self):
        h = lambda t: np.exp(-.3*t*t)*(1+.2*t)
        for r in (.3, .9, 1.7):
            np.testing.assert_allclose(radial_transport(h, r), boundary_average(h, r),
                                       rtol=3e-10, atol=3e-11)

    def test_mellin_modes_match_the_signed_hypergeometric_family(self):
        for x in (.02, .1, .25):
            r = 2*np.arctanh(np.sqrt(x))
            for s in (.5+.4j, .3+.7j, 0., 1.):
                value = radial_transport(lambda t: np.exp((s-.5)*t), r)
                np.testing.assert_allclose(value, signed_spherical(x, -1, s), atol=2e-12)

    def test_both_signed_casimir_equations(self):
        for epsilon in (-1, 1):
            for x in (.04, .15, .3):
                for s in (.5+.4j, .3+.7j, 1.5, 2.):
                    a, b, c = 2-2*s, 2*s, 2.
                    y = epsilon*x/(1+epsilon*x)
                    f = hypergeometric_series(a, b, c, y)
                    fy = a*b/c*hypergeometric_series(a+1, b+1, c+1, y)
                    fyy = a*b*(a+1)*(b+1)/(c*(c+1))*hypergeometric_series(a+2, b+2, c+2, y)
                    yp = epsilon/(1+epsilon*x)**2
                    ypp = -2/(1+epsilon*x)**3
                    fx, fxx = fy*yp, fyy*yp*yp+fy*ypp
                    casimir = -epsilon*(x*(1+epsilon*x)**2*fxx
                                        +(1+epsilon*x)*(2+epsilon*x)*fx)
                    np.testing.assert_allclose(casimir, 4*s*(s-1)*f, atol=2e-11)

    def test_weyl_symmetry_and_odd_scale_data(self):
        for r in (.1, 1., 3., 12.):
            self.assertLess(abs(radial_transport(lambda t: t*np.exp(-t*t), r)), 1e-14)
        for epsilon in (-1, 1):
            np.testing.assert_allclose(signed_spherical(.2, epsilon, .3+.7j),
                                       signed_spherical(.2, epsilon, .7-.7j), atol=1e-13)

    def test_radial_operator_intertwines_a_compact_smooth_packet(self):
        step = 4e-4
        for r in (.2, .7, 1.4, 3.):
            values = [radial_transport(bump, r+j*step, support=1.) for j in (-2, -1, 0, 1, 2)]
            fm2, fm, f, fp, fp2 = values
            first = (fm2-8*fm+8*fp-fp2)/(12*step)
            second = (-fm2+16*fm-30*f+16*fp-fp2)/(12*step**2)
            actual = second+(1/np.tanh(r/2)+1/np.tanh(r))*first
            expected = radial_transport(lambda t: 4*bump_second(t)-bump(t), r, support=1.)
            np.testing.assert_allclose(actual, expected, rtol=2e-6, atol=2e-7)

    def test_origin_normalization(self):
        self.assertEqual(radial_transport(bump, 0.), bump(np.asarray(0.)))
        np.testing.assert_allclose(radial_transport(bump, 1e-3), bump(np.asarray(0.)), atol=2e-6)

    def test_exact_radial_measure_change(self):
        for r in (.05, .4, 1., 4.):
            x = np.tanh(r/2)**2
            dx = np.tanh(r/2)/np.cosh(r/2)**2
            np.testing.assert_allclose(radial_measure(r), x/(1-x)**3*dx, rtol=1e-13)

    def test_nonzero_mean_has_a_nonintegrable_threshold_tail(self):
        mass = compact_integral(bump)
        for r in (20., 24., 28.):
            f = radial_transport(bump, r, support=1.)
            np.testing.assert_allclose(np.exp(r)*f, mass, rtol=7e-5)
            np.testing.assert_allclose(radial_measure(r)*abs(f)**2, mass**2/16, rtol=1.4e-4)

    def test_zero_mean_has_the_predicted_faster_tail(self):
        self.assertLess(abs(compact_integral(bump_second)), 1e-13)
        moment = compact_integral(lambda t: np.cosh(t/4)*bump_second(t))
        for r in (12., 16., 20.):
            f = radial_transport(bump_second, r, support=1.)
            np.testing.assert_allclose(np.exp(1.5*r)*f, -4*moment/np.pi, rtol=3e-5, atol=1e-8)

    def test_nonreal_casimir_pinning_is_an_algebraic_implication(self):
        for x in (-.3, 0., .2):
            for gamma in (.7, 2., 20.):
                rho = .5+x+1j*gamma
                value = 4*rho*(rho-1)
                self.assertAlmostEqual(value.imag, 8*x*gamma)
                self.assertEqual(abs(value.imag) < 1e-12, x == 0)

    def test_liouville_conjugation_matches_the_radial_operator(self):
        # Differentiate f=u/sqrt(j) independently of the asserted potential.
        step = 2e-4
        for r in (.25, .75, 2., 4.):
            def f(t):
                return np.exp(-t*t)/np.sqrt(radial_measure(t))

            fm2, fm, f0, fp, fp2 = [f(r+j*step) for j in (-2, -1, 0, 1, 2)]
            first = (fm2-8*fm+8*fp-fp2)/(12*step)
            second = (-fm2+16*fm-30*f0+16*fp-fp2)/(12*step**2)
            drift = 1/np.tanh(r/2)+1/np.tanh(r)
            transformed = -np.sqrt(radial_measure(r))*(second+drift*first)
            potential = 1+3/(16*np.sinh(r/2)**2)+1/(16*np.cosh(r/2)**2)
            u = np.exp(-r*r)
            expected = (2-4*r*r+potential)*u
            np.testing.assert_allclose(transformed, expected, rtol=3e-6, atol=2e-7)

    def test_compact_bands_match_explicit_jacobi_polynomials(self):
        for y in (.1, .4, .7):
            x = y/(1-y)
            polynomials = (1., 1-1.5*y, 1-4*y+(10/3)*y*y)
            for ell, expected in enumerate(polynomials):
                for s in (1+ell/2, -ell/2):
                    np.testing.assert_allclose(signed_spherical(x, 1, s),
                                               expected, atol=2e-13)

    def test_invalid_geometric_inputs_are_rejected(self):
        with self.assertRaises(ValueError):
            boundary_factor([1., 0.], [1., 0.])
        with self.assertRaises(ValueError):
            boundary_factor([0., 0.], [0., 0.])
        with self.assertRaises(ValueError):
            radial_transport(bump, -1)


if __name__ == '__main__':
    unittest.main()
