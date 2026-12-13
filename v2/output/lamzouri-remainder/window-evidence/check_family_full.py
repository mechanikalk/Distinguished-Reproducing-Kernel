"""Check the full GL2 conjugacy orbit, including all eight marked reductions.

Run python3 -B check_family_full.py with Python 3.8 or later. This imports
check_family_coordinates.py and check_tower_conjugates.py. Matrices are
row-major tuples in the integral basis (1, delta) with delta**2 = -3.
"""

from collections import Counter
from itertools import product

from check_family_coordinates import conjugate, inverse, pair_mul
from check_tower_conjugates import P, T, frobenius, multiply, reduce_matrix


def marked(q):
    """Solve a*a+b*c=-3 for J=(a,b,c,-a), giving priority to a unit b."""
    for u in range(q):
        if u % 3 == 0:
            continue
        v = pow(u, -1, q)
        for a in range(q):
            other = (-3-a*a)*v % q
            yield a, u, other, -a % q
            if other % 3 == 0:  # c unit, b nonunit
                yield a, other, u, -a % q


def coordinates(j, q):
    a, b, c, _ = j
    return (3*c-b) % q, ((3*c+b) % q, -2*a % q)


def angle(z, q, lam):
    """Least of the three angular residues, with precision capped at 27."""
    m = min(q, 27)
    w = pair_mul(lam, z)
    v = pair_mul(lam, w)
    return min((x % m, y % m) for x, y in (z, w, v))


def check_level(r):
    q = 3**r
    branch_size = 9**(r-1)
    half = pow(2, -1, q)
    f = frobenius(q)
    x, y = T*half % q, -f[1]*half % q
    pi = (x, -3*y % q, y, x)
    assert conjugate((0, -2, 1, -3), pi, q) == f
    pi_inv = inverse(pi, q)
    lam = tuple(c*pow(P, -1, q) % q for c in pair_mul((x, y), (x, y)))
    assert tuple(v % min(q, 27) for v in lam) == (13 % min(q, 27), 4 % min(q, 27))

    def advance(j):
        return multiply(multiply(pi, j, q), pi_inv, q)

    model = (0, -3 % q, 1, 0)
    reductions = Counter()
    exceptional = (set(), set())
    unseen = set()
    for j in marked(q):
        a, b, c, d = j
        assert (a+d) % q == (a*a+b*c+3) % q == 0
        # The two columns v, Jv give an invertible change of frame.
        basis = (0, b, 1, d) if b % 3 else (1, a, 0, c)
        assert (basis[0]*basis[3]-basis[1]*basis[2]) % 3
        assert multiply(j, basis, q) == multiply(basis, model, q)
        reductions[reduce_matrix(j, 3)] += 1
        h, z = coordinates(j, q)
        assert (z[0]**2 + 3*z[1]**2 - h*h + 36) % q == 0
        hz = coordinates(advance(j), q)
        assert hz == (h, tuple(t % q for t in pair_mul(lam, z)))
        if h % 3:
            unseen.add(j)
        else:
            assert c % 3 and a % 3 == 0
            exceptional[c % 3 - 1].add(j)

    assert len(reductions) == 8 and set(reductions.values()) == {branch_size}
    assert len(unseen) == 6*branch_size
    # Check the two remaining reductions independently against the old
    # parameter chart and its negative, in the same integral basis.
    chart = {conjugate((1-3*b, 3*a, a, 1+3*b), model, q)
             for a, b in product(range(q//3), repeat=2)}
    assert len(chart) == branch_size and chart == exceptional[0]
    assert {tuple(-v % q for v in j) for j in chart} == exceptional[1]

    labels = set()
    per_h = Counter()
    period = 3**max(1, r-2)
    while unseen:
        first = j = unseen.pop()
        h, z = coordinates(j, q)
        key = h, angle(z, q, lam)
        assert key not in labels  # no two orbits have the same label
        labels.add(key)
        per_h[h] += 1
        size = 0
        while True:
            j = advance(j)
            size += 1
            if j == first:
                break
            unseen.remove(j)
            h1, z1 = coordinates(j, q)
            assert (h1, angle(z1, q, lam)) == key
        assert size == period
    assert len(labels)*period == 6*branch_size
    assert set(per_h) == {h for h in range(q) if h % 3}
    assert set(per_h.values()) == {q//period}
    print(f"{r} | {8*branch_size} | {len(reductions)} | {6*branch_size} | "
          f"{branch_size} | {period} | {len(labels)} | {q//period}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    print("r | total | reductions | H unit | each other branch | unit period | "
          "unit orbits | orbits per unit H")
    for level in range(1, 7):
        check_level(level)
