import unittest
from pathlib import Path

import numpy as np
from flint import arb

import certify_response_deficiency
from compact_kernel_orbit import (coherent_section, positive_root,
                                 finite_embedding_audit, faithful_moment_one_bounds,
                                 certify_separation)
from faithful_packet_cancellation import moment


class CompactOrbitTests(unittest.TestCase):
    def test_section_dimension_and_norm(self):
        z = np.array([1., 1j, -1.])/np.sqrt(3)
        for n in (1, 2, 5, 9):
            vector = coherent_section(z, n)
            self.assertEqual(len(vector), (3*n+1)*(3*n+2)//2)
            self.assertAlmostEqual(np.vdot(vector, vector).real, 1., places=13)

    def test_section_inner_product_is_actual_kernel(self):
        z = np.array([1., 1j, 1.])/np.sqrt(3)
        w = np.array([1., 2., -.5j])/np.sqrt(5.25)
        for n in (1, 2, 5):
            observed = np.vdot(coherent_section(z, n), coherent_section(w, n))
            np.testing.assert_allclose(observed, np.vdot(z, w)**(3*n), atol=2e-15)

    def test_orthogonal_points_cancel_each_grade(self):
        for n in range(1, 10):
            z = coherent_section([1, 0, 0], n)
            w = coherent_section([0, 1, 0], n)
            self.assertEqual(np.vdot(z, w), 0)

    def test_unitary_change_of_frame_preserves_kernel(self):
        rng = np.random.default_rng(401)
        unitary, _ = np.linalg.qr(rng.normal(size=(3, 3))+1j*rng.normal(size=(3, 3)))
        unitary[:, 0] /= np.linalg.det(unitary)
        z, w = unitary[:, 0], unitary[:, 1]
        for n in (1, 3, 7):
            self.assertLess(abs(np.vdot(coherent_section(z, n), coherent_section(w, n))), 2e-15)

    def test_grade_zero_and_bad_representatives_rejected(self):
        for grade in (0, -1, 1.5):
            with self.assertRaises(ValueError):
                coherent_section([1, 0, 0], grade)
        with self.assertRaises(ValueError):
            coherent_section([2, 0, 0], 1)

    def test_exact_mixed_block_algebra_in_finite_section(self):
        result = finite_embedding_audit(32)
        for key in ('D_star_D_minus_Q_norm', 'E_star_D_norm',
                    'F_star_E_minus_M_norm', 'F_star_F_minus_G_norm'):
            self.assertLess(result[key], 2e-12)
        self.assertGreater(result['Q_off_diagonal_norm'], .1)
        self.assertFalse(result['all_mode_positivity_certificate'])

    def test_indefinite_square_root_is_not_clipped(self):
        with self.assertRaises(ValueError):
            positive_root(np.diag([1., -1e-15]))
        with self.assertRaises(ValueError):
            positive_root(np.diag([1., 0.]))

    def test_infinite_product_enclosures_are_nested(self):
        lo8, hi8 = faithful_moment_one_bounds(8)
        lo32, hi32 = faithful_moment_one_bounds(32)
        self.assertTrue(lo32 > lo8)
        self.assertTrue(hi32 < hi8)
        self.assertGreater(lo32, 1)
        self.assertAlmostEqual(float(lo32), float(moment(1.).real), places=13)

    def test_positive_global_separation_certificate(self):
        path = Path(certify_response_deficiency.__file__).with_name(
            'response_deficiency_certificate_refined.json')
        result = certify_separation(path)
        self.assertTrue(arb(result['laplace_difference_lower']) > 0)
        self.assertTrue(arb(result['laplace_difference_upper']) < 1)
        self.assertFalse(result['arithmetic_zeros_used'])
        self.assertFalse(result['all_width_transport_constructed'])
        self.assertFalse(result['compact_geometry_selects_boundary_phase'])

    def test_rank_one_resolvent_sign_in_independent_derivative_model(self):
        # Independent check in ordinary L2(-1/2,1/2), not arithmetic input.
        # theta=0 is periodic, theta=pi antiperiodic; test vector g=1.
        k = np.arange(-40000, 40000)
        eigenvalues = (2*k+1)*np.pi
        anti_resolvent_imaginary = np.sum(4/(eigenvalues**2*(1+eigenvalues**2)))
        observed_difference = 1-anti_resolvent_imaginary
        exact_difference = 2*np.tanh(.5)
        self.assertAlmostEqual(observed_difference, exact_difference, places=12)

    def test_cayley_defect_matching_sign(self):
        for theta in (0., .7, np.pi):
            boundary = np.array([1., np.exp(1j*theta)])
            adjoint_action = np.array([1j, -1j])*boundary
            source = adjoint_action+1j*boundary
            image = adjoint_action-1j*boundary
            np.testing.assert_allclose(source, [2j, 0], atol=1e-15)
            np.testing.assert_allclose(image/(2j), [0, -np.exp(1j*theta)], atol=1e-15)

    def test_rational_orbit_step_converges_without_spectral_fitting(self):
        frequencies = np.array([-8., -.2, 0., 1.3, 4.])
        t = .7
        errors = []
        for n in (100, 200, 400):
            step = (1-1j*t*frequencies/(2*n))/(1+1j*t*frequencies/(2*n))
            errors.append(np.max(np.abs(step**n-np.exp(-1j*t*frequencies))))
            np.testing.assert_allclose(np.abs(step), 1., atol=1e-15)
        self.assertLess(errors[1], errors[0]/3)
        self.assertLess(errors[2], errors[1]/3)


if __name__ == '__main__':
    unittest.main()
