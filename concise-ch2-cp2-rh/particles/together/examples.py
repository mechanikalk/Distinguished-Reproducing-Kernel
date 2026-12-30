"""Finite, exact comparisons of simultaneous return. No data enter Lean."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
import unittest


def load_controls():
    # Probe loads covariance/cases.py by path. That module imports the
    # rotations package's examples.py, whose name may refer to this file.
    spec = spec_from_file_location("probe_cases",
                                   Path(__file__).resolve().parents[1] / "probe" / "cases.py")
    module = module_from_spec(spec)
    old_path = sys.path[:]
    old_examples = sys.modules.pop("examples", None)
    try:
        spec.loader.exec_module(module)
        from test_mixing import PHASES
        return module, PHASES
    finally:
        sys.path[:] = old_path
        sys.modules.pop("examples", None)
        if old_examples is not None:
            sys.modules["examples"] = old_examples


probe, PHASES = load_controls()
cv = probe.cv
ZERO, ONE, THIRD = probe.ZERO, probe.ONE, probe.THIRD
BLANK = probe.BLANK + probe.BLANK
CUBIC_ZERO = (ZERO,)*4


def columns(t):
    """Pull back both inputs. Recover all coefficients from e,f and e,f,e+f."""
    pairs = cv.tables(probe.AXES, t)
    # Order the columns as A·AA, A·AB, A·BB, B·AA, B·AB, B·BB.
    return tuple(h+j for side in zip(*pairs) for h, j in map(probe.slices, side))


def difference(left, right):
    return tuple(x+(-y) for x, y in zip(left, right))


def residuals(a, b):
    """Full coefficient columns of the sum of the two pullbacks minus identity."""
    left = columns(cv.diagonal(a, b))
    right = columns(cv.diagonal(b, a))
    return tuple(tuple(x+y+(-z) for x, y, z in zip(l, r, base))
                 for l, r, base in zip(left, right, columns(cv.IDENTITY)))


def hidden(p, q):
    """Coefficients of the area times the linear reading with coordinates p,q."""
    return ZERO, p, q, -p, -q, ZERO


def rank(rows):
    """Exact elimination in the example field."""
    pivot = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(pivot, len(rows)) if rows[i][j] != ZERO), None)
        if i is None:
            continue
        rows[pivot], rows[i] = rows[i], rows[pivot]
        row = cv.multiply(probe.inverse(rows[pivot][j]), rows[pivot])
        for k in range(pivot+1, len(rows)):
            rows[k] = [x+(-rows[k][j])*y for x, y in zip(rows[k], row)]
        pivot += 1
    return pivot


class TogetherTests(unittest.TestCase):
    def test_independent_gains(self):
        # Each of the six basis columns already has one gain. A nonzero
        # eigenvector must have a nonzero coefficient and share its gain.
        for a, b in cv.ORIENTATIONS:
            basis = columns(cv.IDENTITY)
            errors = residuals(a, b)
            gains = []
            for i, (column, error) in enumerate(zip(basis, errors)):
                gain = column[i]+error[i]
                self.assertEqual(tuple(x+y for x, y in zip(column, error)),
                                 cv.multiply(gain, column))
                gains.append(gain)
            self.assertEqual(set(gains), {ONE, -probe.TWO})
            for phase in PHASES:
                for h in cv.orbit_for(a, b, phase):
                    images = columns(cv.matrix(h))
                    # For an incoming gain keep its columns. For each
                    # outgoing gain kill coordinates of all other gains.
                    for left in set(gains):
                        for right in set(gains):
                            block = [[p[j] for p, g in zip(images, gains) if g == left]
                                     for j, k in enumerate(gains) if k != right]
                            dimension = gains.count(left) - rank(block)
                            self.assertEqual(dimension, 2 if left == right == ONE else 0)

    def test_first_return_and_false_positives(self):
        basis = columns(cv.IDENTITY)
        self.assertEqual(basis, tuple(tuple(ONE if i == j else ZERO for i in range(6))
                                      for j in range(6)))
        for a, b in cv.ORIENTATIONS:
            errors = residuals(a, b)
            # The full linear test kills precisely H_AA and J_BB.
            self.assertEqual(errors, (cv.multiply(-probe.THREE, basis[0]), BLANK, BLANK,
                                      BLANK, BLANK, cv.multiply(-probe.THREE, basis[5])))
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            # A(x)A(y)B(y) and B(x)A(y)^2 pass, both with diagonal A²B.
            for i, q in ((1, -THIRD), (3, probe.TWO*THIRD)):
                h, j = basis[i][:3], basis[i][3:]
                self.assertEqual(errors[i], BLANK)
                self.assertEqual(probe.diagonal(h, j), (ZERO, ONE, ZERO, ZERO))
                self.assertEqual(probe.ratio(zip(h, j), probe.A, r, s), q)

    def check_columns(self, t):
        self.assertEqual(cv.gram(t), cv.IDENTITY)
        (u, v), (w, z) = t
        images = columns(t)
        # Restrict the second test to the four columns that pass the first.
        # The two copies of each diagonal monomial must contribute equally.
        first, second, third, fourth = ((p[0], p[5]) for p in images[1:5])
        self.assertEqual((first, second), (third, fourth))
        self.assertEqual(first, (u*u*w, v*v*z))
        self.assertEqual(second, (u*w*w, v*z*z))
        det = cv.wedge(first, second)
        self.assertEqual(det, u*v*w*z*cv.wedge(*t))
        mixes = u != ZERO and w != ZERO
        self.assertEqual(det != ZERO, mixes)
        if not mixes:
            self.assertEqual((first, second), ((ZERO, ZERO), (ZERO, ZERO)))
        # Thus each mixing frame forces both remaining diagonal sums to
        # vanish. The two independent differences span exactly the kernel.
        return mixes, (difference(images[1], images[3]), difference(images[2], images[4]))

    def test_both_comparisons_and_probe(self):
        self.assertEqual(self.check_columns(cv.IDENTITY)[1], (hidden(ONE, ZERO), hidden(ZERO, ONE)))
        for a, b in cv.ORIENTATIONS:
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            counts = Counter()
            for t in cv.frames(cv.orbit_for(a, b, cv.PHASE)):
                mixes, pair = self.check_columns(t)
                counts[mixes] += 1
                rt, st = cv.conjugate(t, r), cv.conjugate(t, s)
                for row, table in zip(t, pair):
                    # Independently compare with the whole transformed area.
                    self.assertEqual(table, hidden(*cv.multiply(cv.wedge(*t), row)))
                    h, j = table[:3], table[3:]
                    self.assertEqual(probe.diagonal(h, j), CUBIC_ZERO)
                    self.assertNotEqual(h, probe.BLANK)
                    self.assertNotEqual(j, probe.BLANK)
                    self.assertEqual(probe.ratio(zip(h, j), probe.A, r, s), probe.NONE)
                    self.assertEqual(probe.ratio(zip(h, j), t[0], rt, st), probe.NONE)
            self.assertEqual(counts, {False: 128, True: 14})

    def test_pairing_alone_loses_the_relative_sign(self):
        # In the recovered quadratic metric the squared lengths of
        # A^2, AB, B^2 are 1/3, 1/6, 1/3. Keep the full row Gram matrix.
        def entry(u, v):
            return (probe.TWO*u[0]*v[0].star() + u[1]*v[1].star()
                    + probe.TWO*u[2]*v[2].star())

        def six_gram(table):
            h, j = table[:3], table[3:]
            return tuple(tuple(entry(u, v) for v in (h, j)) for u in (h, j))

        def symmetric(p, q):
            return ZERO, p, q, p, q, ZERO

        for build in (hidden, symmetric):
            left, right = build(*probe.A), build(*probe.B)
            self.assertEqual(six_gram(left), cv.diagonal(ONE, probe.TWO))
            self.assertEqual(six_gram(right), cv.diagonal(probe.TWO, ONE))
            self.assertEqual(cv.add(six_gram(left), six_gram(right)),
                             cv.scale(probe.THREE, cv.IDENTITY))
            for table in (left, right):
                self.assertEqual(probe.diagonal(table[:3], table[3:]) == CUBIC_ZERO,
                                 build is hidden)
        # The mixed line still sees the sign. Check the cross terms
        # independently in both orientations of the critical pair.
        for p, q in cv.ORIENTATIONS:
            a, b = p*p.star(), q*q.star()
            for sign, build in ((-ONE, hidden), (ONE, symmetric)):
                cross = sign*p*q.star()
                self.assertEqual(six_gram(build(p, q)),
                                 ((a+probe.TWO*b, cross),
                                  (cross.star(), probe.TWO*a+b)))

        # Reflect the second input alone. Every row pairing survives
        # even on a mixed family, while both definite diagonals change.
        def all_rows(left, right):
            return left[:3], left[3:], right[:3], right[3:]

        frame = all_rows(hidden(*probe.A), hidden(*probe.B))
        flipped = all_rows(cv.multiply(-ONE, symmetric(*probe.A)), symmetric(*probe.B))
        self.assertEqual(flipped, tuple((u, -v, w) for u, v, w in frame))
        for x, y in zip(frame, flipped):
            self.assertEqual([entry(x, z) for z in frame], [entry(y, z) for z in flipped])

    def test_joint_transport_of_a_linear_family(self):
        # A linear map from A,B into the six coefficients has twelve
        # unknowns. Test F(Z)(Tx,Ty) = F(Z composed with T)(x,y)
        # for the two determinant-one motions, without a diagonal test.
        def equations(t):
            self.assertEqual(cv.wedge(*t), ONE)
            cols = columns(t)
            return [tuple((cols[j][i] if k == l else ZERO)
                          + (-t[k][l] if i == j else ZERO)
                          for l in range(2) for j in range(6))
                    for k in range(2) for i in range(6)]

        candidate = hidden(*probe.A) + hidden(*probe.B)
        for a, b in cv.ORIENTATIONS:
            r = equations(cv.diagonal(a, b))
            self.assertEqual(12-rank(r[:]), 4)
            for phase in PHASES:
                for h in cv.orbit_for(a, b, phase):
                    u = equations(cv.matrix(h))
                    self.assertEqual(12-rank(u[:]), 6)
                    self.assertEqual(12-rank(r+u), 1)
                    for row in r+u:
                        self.assertEqual(sum((x*y for x, y in zip(row, candidate)), ZERO), ZERO)

    def test_exact_area_motions(self):
        for a, b in cv.ORIENTATIONS:
            for phase in PHASES:
                turns = tuple(map(cv.matrix, cv.orbit_for(a, b, phase)))
                for t, v, w in zip(turns, turns[1:]+turns[:1], turns[2:]+turns[:2]):
                    self.assertEqual(cv.matmul(t, v), w)
                    self.assertTrue(self.check_columns(t)[0])


if __name__ == "__main__":
    unittest.main()
