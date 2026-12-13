"""Check the conjugate chart and Frobenius labels at levels 3 through 3**6.

Run python3 -B check_family_coordinates.py with Python 3.8 or later.
The companion script supplies the original matrix orbit and P-256 constants.
Pairs encode a+b*delta in the ring with delta**2 = -3.
"""

from collections import Counter, defaultdict
from itertools import product

from check_tower_conjugates import C, D, I, N, P, T, frobenius, multiply, orbit, reduce_matrix


def pair_mul(u, v):
    a, b = u
    c, d = v
    return a*c - 3*b*d, a*d + b*c


def residue(u, h):
    """Canonical pair modulo delta**h, also for odd h."""
    return u[0] % (3**((h+1)//2)), u[1] % (3**(h//2))


def label(w, length):
    """Return conductor, unit norm, and least residual pair in the angular cycle.

    The level fixes length, so the conductor determines the valuation.
    The zero class has no unit and uses a separate singleton label.
    """
    if w == (0, 0):
        return (0, None, None)
    h, (a, b) = length, w
    while a % 3 == 0:
        a, b = b, -(a//3)  # divide by delta
        h -= 1
    assert h > 0
    norm = (a*a + 3*b*b) % (3**((h+1)//2))
    u = a, b
    angles = []
    for _ in range(3):
        angles.append(residue(u, min(h, 6)))
        u = pair_mul((13, 4), u)
    assert residue(u, min(h, 6)) == angles[0]
    return h, norm, min(angles)


def period(h):
    return 1 if h <= 1 else 3**max(1, (h-4)//2)


def inverse(m, q):
    a, b, c, d = m
    t = pow(a*d - b*c, -1, q)
    return reduce_matrix((t*d, -t*b, -t*c, t*a), q)


def conjugate(g, m, q):
    return multiply(multiply(g, m, q), inverse(g, q), q)


def check_level(r):
    q = 3**r
    length = 2*(r-1)
    half = pow(2, -1, q)
    # Columns are e_2 and (2C+I)e_2 in the original frame.
    basis = (0, -2, 1, -3)
    cubic = (-half, -3*half, half, -half)
    assert conjugate(basis, cubic, q) == reduce_matrix(C, q)

    # Frobenius is multiplication by x+y*delta. Its quotient by the
    # conjugate is lambda = (x+y*delta)**2 / P.
    f = frobenius(q)
    s = f[1]
    assert s % 3 == 1 and (s*s - D//3) % q == 0
    x, y = T*half % q, -s*half % q
    assert (x*x + 3*y*y - P) % q == 0
    assert conjugate(basis, (x, -3*y, y, x), q) == f
    lam = tuple(c*pow(P, -1, q) % q for c in pair_mul((x, y), (x, y)))
    assert residue(lam, min(2*r, 6)) == residue((13, 4), min(2*r, 6))

    points = {}
    for a, b in product(range(q//3), repeat=2):
        frame = (1 - 3*b, 3*a, a, 1 + 3*b)
        points[a, b] = conjugate(multiply(basis, frame, q), cubic, q)
    assert set(points.values()) == orbit(q)
    assert len(points) == len(set(points.values())) == 9**(r-1)

    # Walk actual Frobenius cycles and check the predicted successor,
    # minimal period and complete label at each individual point.
    unseen = set(points)
    f_inv = inverse(f, q)
    assert multiply(f, f_inv, q) == I
    labels = set()
    angles = Counter()
    norms = defaultdict(set)
    cycles = Counter()
    while unseen:
        w0 = w = unseen.pop()
        key = label(w, length)
        assert key not in labels, (r, key)
        labels.add(key)
        h, norm, _ = key
        if h:
            angles[h, norm] += 1
            norms[h].add(norm)
        size = 0
        while True:
            assert label(w, length) == key
            nxt = residue(pair_mul(lam, w), length)
            assert multiply(multiply(f, points[w], q), f_inv, q) == points[nxt]
            size += 1
            if nxt == w0:
                break
            unseen.remove(nxt)
            w = nxt
        assert size == period(h), (r, key, size)
        cycles[size] += 1
    assert (0, None, None) in labels
    for h in range(1, length+1):
        assert norms[h] == set(range(1, 3**((h+1)//2), 3))
        expected = 2 if h <= 3 else 6 if h <= 5 else 18
        assert {angles[h, n] for n in norms[h]} == {expected}
    print(f"{r} | {len(points)} | {len(labels)} | {sorted(cycles.items())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    assert T == P+1-N and D == 4*P-T*T and D % 9 == 3
    print("r | coordinates | distinct labels | (period, cycle count)")
    for level in range(1, 7):
        check_level(level)
    print("Angular counts per norm agree for all tested conductors 1 through 10.")
