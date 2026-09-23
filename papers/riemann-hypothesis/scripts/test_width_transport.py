"""Tests for weighted tails and the stated compact-transport constraints."""

import contextlib
from fractions import Fraction
import io
import math
import unittest

import numpy as np
from flint import ctx

from audit_joint_gram import blocks, overlap
from certify_width_transport import Window, certify
from width_transport_probe import leading_cross


class WidthTransportTests(unittest.TestCase):
    def setUp(self):
        self.precision=ctx.prec
        ctx.prec=160

    def tearDown(self):
        ctx.prec=self.precision

    def test_general_width_coefficients(self):
        modes=list(range(1,13))
        for x in ('3/2','2','9/4'):
            model=Window(x,40)
            q=model.block(modes,modes)
            actual=np.array([[float(q[i,j].mid()) for j in range(12)] for i in range(12)])
            expected=blocks(float(model.x.mid()),12,96)[2]
            np.testing.assert_allclose(actual,expected,atol=4e-14)

    def test_prime_packet_and_chain_bound(self):
        model=Window('2')
        self.assertEqual([n for n,_,_ in model.edges],[2,4,5])
        self.assertEqual([n for n,_,_ in Window('9/4').edges],[2,4,5,8,9])
        self.assertGreater(float(model.weight(257)),.75)
        self.assertGreater(float(model.weight(32769)),float(model.weight(257)))
        for _,shift,_ in model.edges:
            x=float(shift)
            chain=math.ceil(2/x)
            t=overlap(2,64,x)
            self.assertLess(np.linalg.norm(t+t.T,2),2*math.cos(math.pi/(chain+1))+1e-12)

    def test_leading_row_matches_independent_formula(self):
        for x in ('3/2','2','9/4'):
            model=Window(x,40)
            beta,d=leading_cross(float(model.x.mid()),32)
            for m in range(1,33):
                exact,majorant=model.leading_row(m)
                self.assertAlmostEqual(float(exact.mid()),beta[m-1],places=12)
                self.assertAlmostEqual(float(majorant.mid()),d[m-1],places=11)

    def test_cross_remainder_enclosure(self):
        for x in ('3/2','2','9/4'):
            model=Window(x,40)
            for m in (1,2,31,64,127,256):
                columns=[n for n in (2*m,2*m+1,1024,8192,65536) if n>=2*m]
                q=model.block([m],columns)
                beta,d=model.leading_row(m)
                for j,n in enumerate(columns):
                    residual=q[0,j]-(beta/n if m%2==n%2 else 0)
                    self.assertTrue(abs(residual)<d/n**2)

    def test_refined_exponential_enclosures(self):
        rows,cols=[1,2,7,64],[1,2,7,64,65,8193]
        a,b=Window('2',16).block(rows,cols),Window('2',40).block(rows,cols)
        for i in range(len(rows)):
            for j in range(len(cols)):
                self.assertTrue((a[i,j]-b[i,j]).contains(0))

    def test_invalid_scope_rejected(self):
        for x in ('0','-1','3'):
            with self.assertRaises(ValueError):
                Window(x)
        with self.assertRaises(ArithmeticError):
            certify(width='2',low=8,last=32)

    def test_small_weighted_certificate(self):
        with contextlib.redirect_stdout(io.StringIO()):
            report=certify(width='3/2',low=128,last=8192,margin='1/1000')
        self.assertEqual(len(report['positive_pivot_intervals']),128)
        self.assertFalse(report['unbounded_widths_proved'])
        self.assertFalse(report['kernel_transport_identified'])
        self.assertFalse(report['positivity_enforced'])
        self.assertFalse(report['zeros_used'])

    def test_half_density_weight_and_anchor(self):
        for grade in (1,2,4):
            degree=grade-1
            for power in (1,2,5):
                squared_weight=Fraction(2)**(power*(degree-grade))
                self.assertEqual(squared_weight,Fraction(1,2**power))
        # For disjoint translates of a normalized width-one test,
        # the ramified edge squared norm is log(2)*(1+2^-m).
        for count in (4,16,64):
            total=math.log(2)*sum(1+2**(-m) for m in range(2,count+2))
            self.assertGreater(total,count*math.log(2))

    def test_origin_singularity_not_repeated_at_cartan_period(self):
        def regular_part(t):
            return 2*math.cosh(t/2)-1/(2*math.sinh(abs(t)/2))
        for epsilon in (1e-3,1e-5,1e-7):
            self.assertAlmostEqual(epsilon*regular_part(epsilon),-1,delta=3*epsilon)
            self.assertGreater(regular_part(epsilon+2*math.pi),20)

    def test_weighted_square_completion(self):
        model=Window('3/2')
        _,_,q,_,_=blocks(1.5,160,96)
        n=128
        low,cross,high=q[:n,:n],q[:n,n:],q[n:,n:]
        weights=np.array([float(model.weight(j)) for j in range(n+1,161)])
        s=low-(cross/weights)@cross.T
        h=high-np.diag(weights)
        self.assertGreater(np.linalg.eigvalsh(s)[0],0)
        self.assertGreater(np.linalg.eigvalsh(h)[0],0)
        rng=np.random.default_rng(811)
        g=rng.normal(size=160)+1j*rng.normal(size=160)
        u,v=g[:n],g[n:]
        middle=np.sqrt(weights)*v+cross.T@u/np.sqrt(weights)
        value=np.vdot(u,s@u)+np.vdot(middle,middle)+np.vdot(v,h@v)
        self.assertAlmostEqual(value.real,np.vdot(g,q@g).real,places=9)


if __name__=='__main__':
    unittest.main()
