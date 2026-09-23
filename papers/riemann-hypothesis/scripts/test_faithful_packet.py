import unittest

import numpy as np

from faithful_packet_cancellation import (
    PacketArithmetic, fourier, fourier_lower_bound, moment, prime_ideal_powers,
    product_tail_relative_bound, sinhc,
)


class FaithfulPacketTests(unittest.TestCase):
    def test_removable_values(self):
        self.assertEqual(sinhc(0),1)
        for z in (0,1,-1):
            self.assertTrue(np.isfinite(moment(z)))
        self.assertAlmostEqual(float(moment(0).real),1,places=13)

    def test_transform_reflection_and_conjugation(self):
        for z in (.2+2j,.5+17j,-.5+83j):
            np.testing.assert_allclose(moment(z),moment(-z),rtol=1e-13)
            np.testing.assert_allclose(moment(z).conjugate(),moment(z.conjugate()),rtol=1e-13)

    def test_real_fourier_is_strictly_positive(self):
        xi=np.linspace(-800,800,1001)
        values=fourier(xi)
        self.assertTrue(np.all(values>0))
        np.testing.assert_allclose(values,moment(1j*xi).real,rtol=1e-12,atol=1e-15)

    def test_known_unshifted_sinc_zero_is_not_blind(self):
        xi=np.pi/(.25/4)
        self.assertGreater(float(fourier(xi)),0)
        self.assertGreater(abs(moment(.2+1j*xi)),0)

    def test_explicit_lower_bound(self):
        xi=np.concatenate(([0.],np.geomspace(.01,10000.,300)))
        self.assertTrue(np.all(fourier(xi,factors=36)>=fourier_lower_bound(xi)))

    def test_spectral_unsmoothing_keeps_every_weight(self):
        frequencies=np.array([-73.,-14.,-6.,6.,14.,73.])
        multiplicities=np.array([1.,2.,1.,1.,2.,1.])
        packet=fourier(frequencies)
        spectral_mass=multiplicities*packet**2
        test=np.exp(-frequencies**2/1000.)*np.exp(.3j*frequencies)
        quotient=test/packet
        np.testing.assert_allclose(np.vdot(quotient,spectral_mass*quotient),
                                   np.vdot(test,multiplicities*test),rtol=1e-13)
        np.testing.assert_allclose(frequencies*quotient,
                                   (frequencies*test)/packet,rtol=1e-13)

    def test_coincident_off_line_residues_add_without_modulus_replacement(self):
        coefficient=moment(.2+17j)**2
        self.assertGreater(abs(coefficient.imag),1e-8)
        self.assertGreater(abs(3*coefficient),0)
        self.assertNotAlmostEqual(float(coefficient.real),float(abs(moment(.2+17j))**2),places=8)

    def test_product_tail_estimate(self):
        for z in (.4+40j,.5+200j,5.):
            coarse=moment(z,factors=12)
            fine=moment(z,factors=24)
            difference=abs(fine/coarse-1)
            self.assertLessEqual(difference,product_tail_relative_bound(z,factors=12)+1e-13)

    def test_full_gaussian_prime_packet(self):
        self.assertEqual(prime_ideal_powers(13),
            [(2,2,1),(4,2,1),(5,5,2),(8,2,1),(9,9,1),(13,13,2)])
        packet=prime_ideal_powers(125)
        for event in ((25,5,2),(49,49,1),(64,2,1),(81,9,1),(121,121,1),(125,5,2)):
            self.assertIn(event,packet)
        self.assertFalse(any(n==3 or n==7 for n,_,_ in packet))

    def test_support_and_even_covariance(self):
        model=PacketArithmetic(max_t=2.,samples=16384)
        self.assertEqual(model.overlap(.6),0)
        self.assertGreater(model.overlap(0),0)
        for t in (.1,.7,1.4):
            self.assertEqual(model.covariance(t),model.covariance(-t))
        with self.assertRaises(ValueError):
            model.covariance(2.1)

    def test_separated_and_fourier_gamma_agree(self):
        model=PacketArithmetic(max_t=2.,samples=32768)
        for t in (.8,1.,1.7):
            gamma=np.dot(model.gamma_weights,np.cos(model.xi*t))
            via_fourier=gamma+2*model.half_moment**2*np.cosh(t/2)-model.prime_sum(t)
            self.assertAlmostEqual(via_fourier,model.covariance(t),places=10)

    def test_sample_refinement(self):
        first=PacketArithmetic(max_t=2.,samples=32768)
        second=PacketArithmetic(max_t=2.,samples=65536)
        for t in (0.,.5,.8,1.,1.5,2.):
            self.assertAlmostEqual(first.covariance(t),second.covariance(t),places=5)


if __name__=='__main__':
    unittest.main()
