"""Finite chord and weighted scan checks. No independence or asymptotic claim."""

from fractions import Fraction
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path


rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
error = rows["general"]["error"]
D = 2*3*5*7
A, B = -D**2, 1


def cell(p, x, y):
    def residue(r):
        return r.numerator * pow(r.denominator, -1, p) % p

    return 1 + residue(x) + p*residue(y)


def prefixes(p, marks):
    """Count and index sum up to every prefix of the remaining grid."""
    count = total = 0
    yield count, total
    for i in range(1, p*p+1):
        y, x = divmod(i-1, p)
        if error(A, B, x, y) % p == 0 and i not in marks:
            count += 1
            total += i
        yield count, total


def chord():
    # The third intersection is (r,t). Matching the old sign uses (r,-t).
    x, y = 0, 1
    u, v = Fraction(1, D**2), Fraction(1, D**3)
    slope = (v-y)/(u-x)
    r = slope**2 - x - u
    t = y + slope*(r-x)
    assert x != r and error(A, B, u, v) == 0
    for sign in (1, -1):
        assert error(A, B, x, sign*y) == error(A, B, r, -sign*t) == 0
    print("D", D, "old", x, y, "lift", r, -t)
    print("p  old(+,-)  lift(+,-)")
    for p in (2, 3, 5, 7, 11):
        old = cell(p, x, y), cell(p, x, -y)
        new = cell(p, r, -t), cell(p, r, t)
        print(p, old, new)
        if p == 11:
            assert u.denominator % p and set(old).isdisjoint(new)
            continue
        assert u.denominator % p == 0 and old == new
        for i, j in zip(old, new):
            for prior in (set(), {old[0]}, {old[1]}):
                left = tuple(prefixes(p, prior | {i}))
                right = tuple(prefixes(p, prior | {j}))
                assert left == right
                for m, (c, s) in enumerate(prefixes(p, prior)):
                    drop = int(m >= i and i not in prior)
                    assert left[m] == (c-drop, s-i*drop)


def check():
    chord()
    checked = 0
    print("depth p n head middle tail total p*(total-middle)")
    for curve in ((A, B), (-2, 36), (-1, 1)):
        for depth, g in enumerate(rows["layers"](*curve)[:4]):
            first = tuple(accumulate(g))
            total = rows["totals"](g)
            for p in (1, 5, 7, 11, 12):
                for q in (2, 4, 6, 7, 10, 15, 16, 17, 64, 79):
                    l = isqrt(q)
                    z = q-l
                    for a in range(p):
                        n = p*q+a
                        s = p-a-1
                        # BLfPart at (l,z) and (z,l), followed by BLfMiddle.
                        head = p*(total[l]+z*first[l]) - s*first[l]
                        through_z = p*(total[z]+l*first[z]) - s*first[z]
                        middle = through_z-head
                        v = sum(accumulate(g[m//p] if m % p == 0 else 0
                                           for m in range(1, n+1)))
                        tail = v-through_z
                        # Independent direct weights on three disjoint blocks.
                        terms = [(n+1-p*j)*g[j] for j in range(1, q+1)]
                        assert (head, middle, tail) == (
                            sum(terms[:l]), sum(terms[l:z]), sum(terms[z:]))
                        assert v == p*total[q]-s*first[q]
                        assert p*(v-middle) == p*(head+tail)
                        checked += 1
                        if curve == (A, B) and p in (7, 11) and q == p-1 and a == 0:
                            assert n+1 == cell(p, 0, -1)
                            print(depth, p, n, head, middle, tail, v, p*(v-middle))
    print(checked, "finite weighted splits")


if __name__ == "__main__":
    check()
