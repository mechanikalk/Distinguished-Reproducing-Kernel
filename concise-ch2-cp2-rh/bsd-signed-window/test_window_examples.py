"""Finite readings only. These checks certify neither independence nor fading."""
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest


readings = run_path(str(Path(__file__).resolve().parents[1] / "bsd-chord-return/readings.py"))
curve, cube, affine = (readings[name] for name in ("curve", "cube", "affine"))
total, spaced = affine["total"], affine["spaced"]


class Windows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = readings["MODEL"]
        cls.h = curve["omitted"](*cls.model)
        cls.rows = tuple(curve["layers"](*cls.model))
        cls.limit = len(cls.rows[0])-1

    def test_two_marks_on_one_curve(self):
        # BMkResult at k = 1 supplies the two freedom judgements in Lean.
        # This test only computes the readings that forget the difference.
        f = cube["F"]
        marks = ((f(0), f(0)), (f(1, 4), f(9, 8)))
        for x, y in marks:
            self.assertEqual(x**3+5*x, y*y)
        original, first, *_ = curve["layers"](5, 0)
        for p, size, sums, value in ((7, 6, [127, 111], 1), (13, 8, [736, 648], 5),
                                     (17, 24, [3696, 3411], -7)):
            self.assertNotEqual(curve["omitted"](5, 0) % p, 0)
            full = cube["cells"](5, 0, p)
            remainder = [full - {cube["reduce_pair"](point, p)} for point in marks]
            self.assertEqual([len(grid) for grid in remainder], [size, size])
            self.assertEqual([sum(1+x+p*y for x, y in grid) for grid in remainder], sums)
            self.assertEqual(p-size, value)
            self.assertEqual(first[p], value)
            self.assertEqual(original[p]+1, value)

    def test_finite_search(self):
        # Test byu_find separately from the larger starting point in byu_choice.
        first = []
        for row in self.rows:
            t = total(row)
            first.append(next((n for n in range(64, 1001) if abs(t[n]) > n*n), None))
        self.assertEqual(first, [None, None, None, 64, 64])

    def test_transfer_and_repeated_factors(self):
        for p in (5, 7):
            a = self.rows[0][p]
            self.assertNotEqual(a, 0)
            # Only one new prime, despite the repeated and already omitted factors.
            filtered = [x if gcd(i, 6*p*p) == 1 else 0 for i, x in enumerate(self.rows[0])]
            self.assertEqual(filtered, [x if i % p else 0 for i, x in enumerate(self.rows[0])])
            start = 2*(3*p)**2
            self.assertLess(start, self.limit)
            for row in self.rows:
                t, u = total(row), total(filtered)
                k = max((abs(t[i])+i*i-1)//(i*i) for i in range(2, self.limit+1))
                for n in range(start, self.limit+1):
                    self.assertLessEqual(abs(t[n]), k*n*n)
                    one, two = spaced(t, p, n), spaced(t, p*p, n)
                    self.assertEqual(u[n], t[n]-a*one+p*two)
                    self.assertLessEqual(p*abs(one), k*n*n)
                    self.assertLessEqual(p*p*abs(two), k*n*n)
                    self.assertLessEqual(abs(u[n]), 3*k*n*n)
                filtered = affine["divisors"](filtered)

    def test_choice_witnesses_and_margin(self):
        # Exhibit witnesses directly. The intervals for positive k are enormous,
        # so the second witness says nothing about absence of an excess.
        t = 2*5**2
        s = t*self.h+1
        c, d = (3*5)**2, 3
        alpha, beta = 4*s*c, 8*s*d
        for k in (0, 1, 3):
            ell = beta*k+1
            x = max(64, ell**2)
            y, m = c*x, alpha*x
            n = 2*s*y
            self.assertEqual(n*ell*y-d*k*m*m, n*y)
            if k == 0:
                for row in self.rows:
                    self.assertGreater(abs(total(row)[x]), k*x*x)
                    self.assertLessEqual(x, m)
            for p in (17, 19, 23):
                self.assertIn(p, curve["PRIMES"])
                self.assertNotEqual(t*self.h % p, 0)
                power = p*p if p == 23 else p
                self.assertLessEqual(power, m*m)
                self.assertLess(self.rows[0][power], 0)

    def test_cube_and_first_negative_jump(self):
        for p in (17, 19):
            full = cube["cells"](*self.model, p)
            previous = set()
            for i, marks in enumerate(cube["cube"](readings["CHOICES"])):
                face = {cube["reduce_pair"](point, p) for point in marks}
                self.assertLessEqual(previous, face)
                self.assertLessEqual(face, full)
                if i:
                    self.assertEqual(len(face-previous), 2**(i-1))
                self.assertEqual(p-len(full-face)-2**i+1, self.rows[0][p])
                previous = face
            first = []
            for i, row in enumerate(self.rows):
                self.assertEqual(row[p], p-len(full)+i)
                power = next(q for q in (p, p*p) if row[q] < 0)
                first.append(power)
                t = total(row)
                self.assertEqual(t[power]-2*t[power-1]+t[power-2], row[power])
            self.assertEqual(first, [p]*3+[p*p]*2 if p == 17 else [p]*4+[p*p])

    def test_loss_through_sign_changes(self):
        changes = []
        for row in self.rows:
            t, mass = total(row), total(map(abs, row))
            pos = total(max(0, x) for x in row)
            neg = total(max(0, -x) for x in row)
            previous = 0
            for n in range(250, 1001):
                loss = mass[n]-abs(t[n])
                self.assertEqual(loss, 2*min(pos[n], neg[n]))
                self.assertGreaterEqual(loss, previous)
                self.assertLessEqual(n*n, loss)
                self.assertLessEqual(mass[n], 4*loss)
                previous = loss
            changes.append(any(t[n]*t[n-1] < 0 for n in range(251, 1001)))
        self.assertEqual(changes, [True, True, True, False, False])


if __name__ == "__main__":
    unittest.main()
