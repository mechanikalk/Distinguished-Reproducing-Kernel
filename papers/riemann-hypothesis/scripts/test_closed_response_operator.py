import unittest
from math import factorial

import numpy as np

from closed_response_operator import (
    arithmetic_packet, joint_closure, kernel_remainder, response_compression,
)


class ClosedResponseTests(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(49171)

    def matrix(self, rows, columns):
        return self.rng.normal(size=(rows, columns))+1j*self.rng.normal(size=(rows, columns))

    def test_joint_congruence_keeps_all_cross_terms(self):
        f, e = self.matrix(9,3), self.matrix(9,3)
        g, m, b = f.conj().T@f, e.conj().T@e, f.conj().T@e
        columns = np.column_stack([f-e,e])
        np.testing.assert_allclose(joint_closure(g,m,b), columns.conj().T@columns, atol=2e-14)

    def test_exact_closure_cancels_mixed_block(self):
        e = np.vstack([self.matrix(3,3),np.zeros((3,3))])
        d = np.vstack([np.zeros((3,3)),self.matrix(3,3)])
        f = e+d
        g, m, b = f.conj().T@f, e.conj().T@e, f.conj().T@e
        closed = joint_closure(g,m,b)
        np.testing.assert_allclose(closed[:3,3:],0,atol=1e-14)
        np.testing.assert_allclose(closed[:3,:3],d.conj().T@d,atol=1e-14)

    def test_algebraic_cancellation_does_not_assume_joint_positivity(self):
        result = joint_closure(np.array([[1.]]),np.array([[2.]]),np.array([[2.]]))
        np.testing.assert_allclose(result,np.diag([-1.,2.]))

    def test_projection_is_not_automatic_arithmetic_closure(self):
        f, e = self.matrix(10,3), self.matrix(10,3)
        d, residual = kernel_remainder(f,e)
        np.testing.assert_allclose(e.conj().T@d,0,atol=1e-14)
        self.assertGreater(np.linalg.norm(residual),1)
        self.assertGreater(np.linalg.norm(d-(f-e)),1)

    def test_finite_response_leakage_is_exact_omitted_block(self):
        raw = self.matrix(8,8)
        operator = raw+raw.conj().T
        synthesis = self.matrix(8,3)
        q = synthesis.conj().T@synthesis
        h = synthesis.conj().T@operator@synthesis
        k = synthesis.conj().T@operator@operator@synthesis
        response, leakage = response_compression(q,h,k)
        values, vectors = np.linalg.eigh(q)
        v = synthesis @ ((vectors/np.sqrt(values))@vectors.conj().T)
        cross = (np.eye(8)-v@v.conj().T)@operator@v
        np.testing.assert_allclose(response,v.conj().T@operator@v,atol=2e-13)
        np.testing.assert_allclose(leakage,cross.conj().T@cross,atol=2e-13)

    def test_closed_packet_has_zero_transport_leakage(self):
        operator = np.diag([1.,3.,5.,7.])
        synthesis = np.eye(4)[:,:2]
        q = synthesis.T@synthesis
        h = synthesis.T@operator@synthesis
        k = synthesis.T@operator@operator@synthesis
        _, leakage = response_compression(q,h,k)
        np.testing.assert_allclose(leakage,0,atol=1e-14)

    def test_nonpositive_gram_is_rejected(self):
        with self.assertRaises(ValueError):
            response_compression(np.diag([1.,-1.]),np.eye(2),np.eye(2))

    def test_actual_degree_three_kernel_residual(self):
        def section(z):
            z = np.asarray(z, dtype=complex)
            z /= np.linalg.norm(z)
            return np.array([
                np.sqrt(6/(factorial(a)*factorial(b)*factorial(3-a-b)))
                *z[0]**a*z[1]**b*z[2]**(3-a-b)
                for a in range(4) for b in range(4-a)
            ])
        z, w = np.array([1,1j,2]), np.array([2,1,-1j])
        kz, kw = section(z), section(w)
        np.testing.assert_allclose(np.vdot(kz,kw),
            (np.vdot(z,w)/(np.linalg.norm(z)*np.linalg.norm(w)))**3,atol=1e-14)
        e = np.column_stack([section([1,0,0]),section([0,1,0])])
        f = np.column_stack([kz,kw])
        d, residual = kernel_remainder(f,e)
        b, m = f.conj().T@e, e.conj().T@e
        reduced = f.conj().T@f-b@np.linalg.solve(m,b.conj().T)
        np.testing.assert_allclose(d.conj().T@d,reduced,atol=1e-14)
        self.assertGreater(np.linalg.norm(residual),.1)

    def test_graph_off_diagonal_equation_and_closed_response(self):
        def power(matrix, exponent):
            values, vectors = np.linalg.eigh(matrix)
            return (vectors*values**exponent)@vectors.conj().T
        z = self.matrix(2,3)/3
        gram = np.eye(3)+z.conj().T@z
        j = np.vstack([np.eye(3),z])@power(gram,-.5)
        jp = np.vstack([-z.conj().T,np.eye(2)])@power(np.eye(2)+z@z.conj().T,-.5)
        raw = self.matrix(5,5)
        ambient = raw+raw.conj().T
        h,c,l = ambient[:3,:3],ambient[:3,3:],ambient[3:,3:]
        residual = c.conj().T+l@z-z@h-z@c@z
        np.testing.assert_allclose(jp.conj().T@ambient@j,
            power(np.eye(2)+z@z.conj().T,-.5)@residual@power(gram,-.5),atol=1e-14)
        closed = j@np.diag([1.,2.,4.])@j.conj().T+jp@np.diag([7.,8.])@jp.conj().T
        h,c,l = closed[:3,:3],closed[:3,3:],closed[3:,3:]
        np.testing.assert_allclose(c.conj().T+l@z-z@h-z@c@z,0,atol=2e-14)
        np.testing.assert_allclose(power(gram,.5)@(h+c@z)@power(gram,-.5),
            np.diag([1.,2.,4.]),atol=2e-14)

    def test_arithmetic_hermiticity_and_refinement(self):
        first = arithmetic_packet(4,.9,24.,16384)
        second = arithmetic_packet(4,.9,48.,32768)
        third = arithmetic_packet(4,.9,48.,65536)
        self.assertEqual(first[3],[2,4,5])
        for i in range(3):
            np.testing.assert_allclose(first[i],second[i],rtol=1e-8,atol=2e-8)
            np.testing.assert_allclose(second[i],third[i],rtol=1e-8,atol=2e-8)
        response, leakage = response_compression(*third[:3])
        np.testing.assert_allclose(response,response.conj().T,atol=1e-11)
        self.assertGreater(np.linalg.eigvalsh(leakage)[-1],1)
        np.testing.assert_allclose(response.real,0,atol=1e-10)


if __name__ == '__main__':
    unittest.main()
