import unittest

import numpy as np
from flint import arb, ctx

from certify_response_deficiency import exponential_mode, certify
from certify_width_transport import Window
from audit_joint_gram import blocks, digamma


class ResponseDeficiencyTests(unittest.TestCase):
    def test_exponential_modes_against_quadrature(self):
        ctx.prec=128
        model=Window('1')
        nodes,weights=np.polynomial.legendre.leggauss(160)
        t=nodes/2
        for n in (1,2,7,18):
            phi=np.sqrt(2)*np.sin(n*np.pi*(t+.5))
            for sign in (-1,1):
                expected=np.dot(weights/2,np.exp(sign*t)*phi)
                self.assertAlmostEqual(float(exponential_mode(model,n,sign)),expected,places=12)

    def test_exact_reflection_of_deficiency_coefficients(self):
        ctx.prec=128
        model=Window('1')
        for n in range(1,18):
            a=exponential_mode(model,n,-1)
            b=exponential_mode(model,n,1)
            self.assertTrue((a-(-1)**(n+1)*b).contains(0))

    def test_deficiency_source_identity(self):
        nodes,weights=np.polynomial.legendre.leggauss(160)
        t=nodes/2
        g=(.25-t*t)**8
        derivative=-16*t*(.25-t*t)**7
        for z in (1j,-1j,2+.7j):
            source=np.exp(1j*z*t)
            left=np.dot(weights/2,1j*derivative*source)
            right=z*np.dot(weights/2,g*source)
            np.testing.assert_allclose(left,right,rtol=1e-12,atol=1e-15)

    def test_boundary_green_cancellation(self):
        green=np.diag([-2j,2j])
        for theta in (0,.7,2.1):
            domain=np.array([1,np.exp(1j*theta)])
            self.assertAlmostEqual(abs(domain.conj()@green@domain),0,places=13)
        wrong=np.array([1,1.1])
        self.assertGreater(abs(wrong.conj()@green@wrong),.1)

    def test_unequal_phases_have_nonzero_cross_boundary_form(self):
        u=np.array([1,1])
        v=np.array([1,np.exp(.6j)])
        self.assertGreater(abs(u.conj()@np.diag([-2j,2j])@v),.1)

    def test_galerkin_inverse_has_correct_reflected_norm(self):
        ctx.prec=128
        model=Window('1')
        q=blocks(1.,64)[2]
        bp=np.array([float(exponential_mode(model,n,-1)) for n in range(1,65)])
        bm=np.array([float(exponential_mode(model,n,1)) for n in range(1,65)])
        fp=np.linalg.solve(q,bp)
        fm=np.linalg.solve(q,bm)
        np.testing.assert_allclose(fp,(-1)**np.arange(2,66)*fm,atol=1e-11)
        self.assertAlmostEqual(bp@fp,bm@fm,places=11)

    def test_small_all_mode_error_certificate(self):
        result=certify(low=32,last=4096,terms=32,bits=128)
        self.assertTrue(result['all_residual_modes_bounded'])
        self.assertFalse(result['unbounded_widths_proved'])
        self.assertFalse(result['boundary_phase_selected'])
        self.assertGreater(arb(result['exact_Q_norm_lower']),0)

    def test_invalid_tail_is_rejected(self):
        with self.assertRaises(ValueError):
            certify(low=32,last=40)

    def test_schur_inverse_bound_retains_cross_term(self):
        rng=np.random.default_rng(8719)
        b=5/3
        delta=.01
        cross=rng.normal(size=(3,5))*.1
        schur=np.diag([delta,.05,.2])
        q00=schur+cross@cross.T/b
        lower=np.block([[q00,cross],[cross.T,b*np.eye(5)]])
        q=lower+np.diag([0]*3+[.4]*5)
        r=rng.normal(size=8)
        reduced=r[:3]-cross@r[3:]/b
        inverse_exact=r[3:]@r[3:]/b+reduced@np.linalg.solve(schur,reduced)
        bound=r[3:]@r[3:]/b+reduced@reduced/delta
        self.assertAlmostEqual(r@np.linalg.solve(lower,r),inverse_exact,places=10)
        self.assertLessEqual(r@np.linalg.solve(q,r),inverse_exact+1e-10)
        self.assertLessEqual(inverse_exact,bound+1e-10)

    def test_midpoint_dyadic_round_trip_is_exact(self):
        ctx.prec=160
        coefficient=(arb(2).sqrt()/arb(7)).mid()
        mantissa,exponent=coefficient.man_exp()
        self.assertEqual(coefficient,arb(int(mantissa))*arb(2)**int(exponent))

    def test_separated_covariance_against_fourier_arithmetic_form(self):
        radius=.25
        displacement=.85

        def bump(t):
            x=np.asarray(t)/radius
            out=np.zeros_like(x)
            inside=np.abs(x)<1
            out[inside]=np.exp(-1/(1-x[inside]**2))
            return out

        nodes,weights=np.polynomial.legendre.leggauss(192)
        nodes=radius*nodes
        weights=radius*weights
        g=bump(nodes)

        def moment(a):
            return np.dot(weights,g*np.exp(a*nodes))

        shift=displacement-np.log(2)
        lo,hi=max(-radius,shift-radius),min(radius,shift+radius)
        x,w=np.polynomial.legendre.leggauss(192)
        x=(hi+lo)/2+(hi-lo)*x/2
        overlap=np.dot(w*(hi-lo)/2,bump(x)*bump(x-shift))
        separated=moment(.5)**2*np.exp(displacement/2)
        separated-=np.log(2)/np.sqrt(2)*overlap
        separated-=sum(moment(j+.5)**2*np.exp(-(j+.5)*displacement)
                       for j in range(1,160))

        half_period=64.
        count=65536
        dt=2*half_period/count
        t=-half_period+dt*np.arange(count)
        first,second=bump(t),bump(t-displacement)
        xi=2*np.pi*np.fft.fftfreq(count,dt)
        multiplier=2*(digamma(.5+1j*xi).real-np.log(np.pi))
        multiplier-=2*np.log(2)/np.sqrt(2)*np.cos(xi*np.log(2))
        integral=np.vdot(dt*np.fft.fft(first),
                         multiplier*dt*np.fft.fft(second))/(2*half_period)
        endpoint=2*moment(.5)**2*np.cosh(displacement/2)
        self.assertAlmostEqual(integral.imag,0,places=13)
        self.assertAlmostEqual(integral.real+endpoint,separated,places=10)


if __name__=='__main__':
    unittest.main()
