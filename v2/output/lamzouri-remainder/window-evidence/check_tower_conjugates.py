"""Exhaust the finite Frobenius permutations on one marked cubic orbit.

Run with python3 -B check_tower_conjugates.py (Python 3.8 or later).
The inputs p and n are the P-256 parameters from SEC 2 v2, section 2.4.2.
All matrices are 2 by 2 tuples in row-major order modulo 3**r.
"""

from collections import Counter


P = 115792089210356248762697446949407573530086143415290314195533631308867097853951
N = 115792089210356248762697446949407573529996955224135760342422259061068512044369
T = P + 1 - N
D = 4*P - T*T
C = (1, -1, 3, -2)
I = (1, 0, 0, 1)


def reduce_matrix(x, q):
    return tuple(a % q for a in x)


def multiply(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e + b*g) % q, (a*f + b*h) % q,
            (c*e + d*g) % q, (c*f + d*h) % q)


def linear_combination(a, b, q):
    """Return a*I+b*C."""
    return reduce_matrix((a+b, -b, 3*b, a-2*b), q)


def frobenius(q):
    # Choose the unique Hensel branch s = 1 modulo 3 by exhaustive search.
    s, = (s for s in range(1, q, 3) if (s*s - D//3) % q == 0)
    f = linear_combination((T-s)*pow(2, -1, q), -s, q)
    a, b, c, d = f
    assert (a+d-T) % q == 0 and (a*d-b*c-P) % q == 0
    return f


def from_row(a, b, q):
    # The trace is -1 and the determinant is 1. The upper right entry is a unit.
    d = (-1-a) % q
    return a, b, (a*d-1)*pow(b, -1, q) % q, d


def orbit(q):
    # Generate by actual conjugation and compare with independent row enumeration.
    result = set()
    for u in range(1, q, 3):
        v = pow(u, -1, q)
        for z in range(0, q, 3):
            g, inverse = (u, 0, z, v), (v, 0, -z, u)
            x = multiply(multiply(g, C, q), inverse, q)
            assert multiply(multiply(x, x, q), x, q) == I
            assert reduce_matrix(x, 3) == reduce_matrix(C, 3)
            result.add(x)
    assert len(result) == (q//3)**2
    for a in range(1, q, 3):
        for b in range(2, q, 3):
            assert from_row(a, b, q) in result
    return result


def fixed_children(x, q):
    # Test every lift of the free first row one step further, including r=6.
    f = frobenius(3*q)
    for i in range(3):
        for j in range(3):
            y = from_row(x[0]+i*q, x[1]+j*q, 3*q)
            assert reduce_matrix(y, q) == x
            if multiply(y, f, 3*q) == multiply(f, y, 3*q):
                yield y


def check():
    assert D % 9 == 3 and (T*T-P) % 27 == 0 and (T*T-P) % 81 != 0
    previous = None
    print("r | orbit | fixed by F, F^3, F^9, F^27 | cycles (length:count) | continuing F-fixed")
    for r in range(1, 7):
        q = 3**r
        points = orbit(q)
        f = frobenius(q)
        a, b, c, d = f
        inverse = reduce_matrix(tuple(x*pow(P, -1, q) for x in (d, -b, -c, a)), q)
        assert multiply(f, inverse, q) == I
        perm = {x: multiply(multiply(f, x, q), inverse, q) for x in points}
        assert set(perm.values()) == points
        if previous is not None:
            parents = Counter(reduce_matrix(x, q//3) for x in points)
            assert set(parents) == set(previous) and set(parents.values()) == {9}
            assert all(reduce_matrix(y, q//3) == previous[reduce_matrix(x, q//3)]
                       for x, y in perm.items())
        previous = perm
        fixed = {x for x in points if perm[x] == x}
        step = 3**max(1, r-1)
        assert fixed == {linear_combination((b-1)*pow(2, -1, q), b, q)
                         for b in range(1, q, step)}
        child_counts = {x: len(list(fixed_children(x, q))) for x in fixed}
        assert {x for x in fixed if child_counts[x]} == {reduce_matrix(C, q)}
        assert sum(child_counts.values()) == 3

        unseen = points.copy()
        cycles = Counter()
        while unseen:
            start = x = next(iter(unseen))
            size = 0
            while x in unseen:
                unseen.remove(x)
                x = perm[x]
                size += 1
            assert x == start
            cycles[size] += 1
        counts = []
        power = f
        for k in range(4):
            actual = sum(multiply(power, x, q) == multiply(x, power, q) for x in points)
            assert actual == sum(m*n for m, n in cycles.items() if 3**k % m == 0)
            if k == 0:
                expected = 1 if r == 1 else 3
            else:
                expected = 9**(r-1) if r <= k+3 else 3*9**(k+2)
            assert actual == expected
            counts.append(actual)
            power = multiply(multiply(power, power, q), power, q)
        assert counts[-1] == len(points)
        summary = ", ".join(f"{i}:{cycles[i]}" for i in sorted(cycles))
        print(f"{r} | {len(points)} | {counts} | {summary} | "
              f"{sum(count > 0 for count in child_counts.values())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    check()
