"""Coefficient checks, falsification checks, and the full Arb certificate."""

import contextlib
import io
import math
import unittest

import numpy as np
from flint import arb, arb_mat, ctx

import audit_joint_gram as gram
from certify_remainder_x1 import WidthOne, certify, ldl_positive


def midpoints(matrix):
    return np.array([[float(matrix[i,j].mid()) for j in range(matrix.ncols())]
                     for i in range(matrix.nrows())])


class RemainderTests(unittest.TestCase):
    def setUp(self):
        self.previous_precision = ctx.prec
        ctx.prec = 128

    def tearDown(self):
        ctx.prec = self.previous_precision

    def test_translation_against_integral(self):
        model = WidthOne(24)
        dimension = 12
        nodes, weights = np.polynomial.legendre.leggauss(240)
        shift = math.log(2)
        y = (1-shift)*nodes/2+(1+shift)/2
        k = np.arange(1,dimension+1)*math.pi
        left = math.sqrt(2)*np.sin(y[:,None]*k)
        right = math.sqrt(2)*np.sin((y[:,None]-shift)*k)
        t = left.T@((weights*(1-shift)/2)[:,None]*right)
        exact = np.array([[float(model.translation(m,n)) for n in range(1,dimension+1)]
                          for m in range(1,dimension+1)])
        np.testing.assert_allclose(exact,t+t.T,atol=3e-14)

    def test_full_coefficients_against_previous_formula(self):
        modes = list(range(1,25))
        exact = WidthOne(48).block(modes,modes)
        _,_,expected,_,_ = gram.blocks(1,24,96)
        np.testing.assert_allclose(midpoints(exact),expected,atol=3e-14)

    def test_interval_series_refinement_overlaps(self):
        rows,columns = [1,2,7,64],[1,2,7,64,65,130,8193]
        coarse = WidthOne(12).block(rows,columns)
        refined = WidthOne(48).block(rows,columns)
        for i in range(len(rows)):
            for j in range(len(columns)):
                self.assertTrue((coarse[i,j]-refined[i,j]).contains(0))

    def test_reflection_blocks_are_exact(self):
        modes = list(range(1,15))
        q = WidthOne(24).block(modes,modes)
        for i,m in enumerate(modes):
            for j,n in enumerate(modes):
                if (m-n)%2:
                    self.assertTrue(q[i,j].is_zero())
                self.assertTrue((q[i,j]-q[j,i]).contains(0))

    def test_gamma_boundary_bound_diagnostic(self):
        dimension = 128
        k = np.arange(1,dimension+1)*math.pi
        w = 2*(gram.digamma(.5+1j*k).real-math.log(math.pi))
        gamma,_ = gram.gamma_matrix(1,dimension,96)
        boundary = np.diag(w)-gamma
        self.assertGreater(np.linalg.eigvalsh(boundary)[0],-1e-12)
        self.assertLess(np.linalg.norm(boundary,2),
                        (1+math.exp(-.5))*(math.pi+2/3))

    def test_cross_tail_bound_sample(self):
        rows,columns = [1,2,31,64],[128,129,130,1023,8193,20000]
        model = WidthOne(48)
        q = model.block(rows,columns)
        for i,m in enumerate(rows):
            c = model.cross_row_bound(m)
            for j,n in enumerate(columns):
                self.assertTrue(abs(q[i,j]) < c/n)

    def test_wrong_bounds_do_not_certify(self):
        with self.assertRaises(ArithmeticError):
            certify(low=8,last=128)
        with self.assertRaises(ValueError):
            WidthOne(24).uncomputed_cross_bound(64,100)
        with self.assertRaises(ArithmeticError):
            ldl_positive(arb_mat([[1,2],[2,1]]))
        with self.assertRaises(ArithmeticError):
            ldl_positive(arb_mat([[arb(0,1)]]))

    def test_infinite_mode_certificate(self):
        with contextlib.redirect_stdout(io.StringIO()):
            report = certify()
        self.assertEqual(report['verified_finite_schur_margin'],'1/100')
        self.assertEqual(len(report['positive_ldl_pivots']),64)
        self.assertTrue(report['all_sine_modes_accounted_for'])
        self.assertFalse(report['compact_transport_constructed'])
        self.assertFalse(report['arithmetic_zeros_used'])
        self.assertFalse(report['positivity_enforced'])

    def test_completed_square_identity_on_finite_model(self):
        # Regression test only. Infinite positivity is certified separately.
        _,_,q,_,_ = gram.blocks(1,160,96)
        low,b = 64,5/3
        a,cross,c = q[:low,:low],q[:low,low:],q[low:,low:]
        s = a-cross@cross.T/b
        h = c-b*np.eye(len(c))
        self.assertGreater(np.linalg.eigvalsh(s)[0],0)
        self.assertGreater(np.linalg.eigvalsh(h)[0],0)
        rng = np.random.default_rng(701)
        g = rng.normal(size=len(q))+1j*rng.normal(size=len(q))
        u,v = g[:low],g[low:]
        middle = math.sqrt(b)*v+cross.T@u/math.sqrt(b)
        reconstructed = np.vdot(u,s@u)+np.vdot(middle,middle)+np.vdot(v,h@v)
        self.assertAlmostEqual(reconstructed.real,np.vdot(g,q@g).real,places=10)
        self.assertLess(abs(reconstructed.imag),1e-10)


if __name__ == '__main__':
    unittest.main()
