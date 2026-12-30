"""External exact checks of odd comparisons. Composite marks use the same
NormStep as the original RH reading. Only immediate restrictions are prime edges.
Run with python3 -B odd-agreement/test_odd.py from the RH root.
"""

from itertools import permutations, product
from math import gcd, prod

# Coefficients in Z[z] are ordered from constant term up. Zero is ().
ZERO, ONE, Z = (), (1,), (0, 1)


def trim(p):
    while p and not p[-1]:
        p = p[:-1]
    return p


def add(p, q, factor=1):
    n = max(len(p), len(q))
    return trim(tuple(a + factor*b for a, b in
                      zip(p + (0,)*(n-len(p)), q + (0,)*(n-len(q)))))


def linear(p, n):
    """Multiply by z+n."""
    return add((0,) + p, p, n)


def common(p, q):
    """Primitive gcd over Q[z] using only integer pseudo-remainders."""
    while q:
        while p and len(p) >= len(q):
            p = add(tuple(q[-1]*v for v in p), (0,)*(len(p)-len(q)) + q, -p[-1])
            if p:
                divisor = gcd(*p)
                p = tuple(v//divisor for v in p)
        p, q = q, p
    if not p:
        return ZERO
    lead = gcd(*p) if p[-1] > 0 else -gcd(*p)
    return tuple(v//lead for v in p)


def at(p, z):
    x = 0
    for a in reversed(p):
        x = x*z + a
    return x


def trace(word):
    """RHColumns starts at (1,1), (0,1). Check against the plain product."""
    u, h, v, g = ONE, ONE, ZERO, ONE
    a, b, c, d = ONE, ZERO, ZERO, ONE
    for n in word:
        h, g = add(h, (0,) + u), add(g, (0,) + v)
        u, v = add(h, u, n), add(g, v, n)
        a, b, c, d = (add(linear(a, n), c), add(linear(b, n), d),
                      add((0,) + a, c), add((0,) + b, d))
    assert (u, h, v, g) == (add(a, b), add(c, d), b, d)
    diagonal = add(add(u, v, -1), g)
    assert diagonal == add(a, d)
    return diagonal


def gap(a, b):
    return add(trace(a), trace(b), -1)


def repeat_swap():
    for x in (2, 4, 5, 9, 17):
        prev, cur = ZERO, (0, 44)
        for k in range(17):
            tail = (x,)*k
            p = gap((2, 5, 9, 13) + tail, (2, 9, 5, 13) + tail)
            assert p == cur and (at(p, -1-x) == 0) == (k % 2 == 1)
            prev, cur = cur, add(linear(cur, 1+x), prev, -x)
    print("Original swap, five repeated norms, lengths 4 through 20 passed.")


def all_orders():
    # Exhaust all placements of the two exceptions, even when their norms coincide.
    count = 0
    for x in (2, 4, 5, 9, 17):
        for r in (13, 29):
            for d in range(4, 14):
                base = trace((x,)*(d-2) + (13, r))
                shared = ZERO
                for j, k in permutations(range(d), 2):
                    word = [x]*d
                    word[j], word[k] = 13, r
                    shared = common(shared, add(trace(word), base, -1))
                    count += 1
                assert shared == (linear(Z, x+1) if d % 2 else Z)
    # Same parameter for the two five-step comparisons, both on prime marks.
    gaps = [gap((2, 2, 5, 5, x), (2, 5, 2, 5, x)) for x in (2, 5)]
    assert gaps == [(0, 27, 9), (0, 54, 9)] and common(*gaps) == Z
    print(count, "labelled placements passed. Both five-step tests share only zero.")


def mixed_odd():
    # Norm x belongs to p. Group the same p^5 into 1, 3 or 5 unrestricted marks.
    for x in (2, 4, 5, 9, 17):
        a, b, c = (x, x, x**3), (x, x*x, x*x), (x,)*5
        k = x*(x-1)**2
        assert gap(a, b) == (0, k*(x+1), k)
        assert common(gap(a, b), gap(a, c)) == Z
        assert common(gap(a, b), gap(a, (x**5,))) == Z
        assert at(trace(a), -1-x) == -x*(x**3-x) and at(trace(c), -1-x) == 0
        # Distinct comparison with endpoint p^3 and odd lengths 3 and 1.
        assert at(trace((x,)*3), -1-x) == 0
        assert at(trace((x**3,)), -1-x) == x**3-x
    print("Mixed odd groupings of a single fifth power force zero for each example.")


def endpoint(marks):
    a, b = 1, 0
    for x, y in marks:
        a, b = a*x - b*y, a*y + b*x
    return a, b


def norm(p):
    return p[0]**2 + p[1]**2


def composite():
    # 2 = (1+i)(1-i). Both factors are nonunits. Their smaller norm certifies
    # the strict intermediate sublattice 2 Z[i] < (1+i) Z[i] < Z[i].
    p, r, q, y = (1, 1), (1, -1), (2, 0), (2, 1)
    assert endpoint((p, r)) == q and 1 < norm(p) == norm(r) < norm(q) == 4
    coarse = ((q, q, y, y, q), (q, y, q, y, q))
    fine = ((q, p, r, y, y, p, r), (q, y, p, r, y, p, r))
    assert {endpoint(w) for w in coarse + fine} == {(24, 32)}
    values = tuple(at(trace(tuple(map(norm, w))), -5) for w in coarse + fine)
    assert values == (36, 36, 156, 96)
    base, reverse = (2, 5, 9, 13), (2, 9, 5, 13)
    assert [at(trace(w + tail), -5) for tail in [(4,), (2, 2)]
            for w in [base, reverse]] == [166, 166, -404, 36]
    print("One endpoint 24+32i at shift -5. Five-step traces 36,36 become 156,96 at seven.")


def same_endpoint():
    # Pin all four initial Gaussian marks and preserve the product, not just its norm.
    a, b, c, d = (1, 1), (2, 1), (3, 0), (3, 2)
    q, l, r = (2, 0), (1, 1), (1, -1)
    assert endpoint((l, r)) == endpoint((r, l)) == q
    bases = ((a, b, c, d), (a, c, b, d))
    for tail, expected in [((q,), (166, 166)), ((q, q), (216, -664)),
                           ((q, q, q), (-664, -664)), ((q,)*5, (2656, 2656)),
                           ((l, r, q, r, l), (-4184, 1096))]:
        paths = [w + tail for w in bases]
        assert endpoint(paths[0]) == endpoint(paths[1])
        if tail in [(q, q, q), (l, r, q, r, l)]:
            assert endpoint(paths[0]) == (-72, 264)
        assert tuple(at(trace(tuple(map(norm, w))), -5) for w in paths) == expected
    print("At endpoint -72+264i, the seven-step traces are -664,-664 and the nine-step traces -4184,1096.")


def refinement():
    # U is the scaled amplitude of RHColumns' first column from (1,1).
    # At z=−1−N the continuant has diagonal entries n−N.
    def amplitude(word, N):
        u, h = 1, 1
        for n in word:
            h -= (1+N)*u
            u = n*u + h
        return u

    count = 0
    for k in range(2, 6):
        for c in product((2, 4, 5, 9), repeat=k):
            N = prod(c)
            z = -1-N
            left, right = (2, 5, 9, 13), (2, 9, 5, 13)
            coarse = (N, N, N)
            fine = c + (N,) + c[::-1]
            assert prod(coarse) == prod(fine) == N**3
            assert at(gap(left + coarse, right + coarse), z) == 0
            # Refining a single slot may change the parity of the whole path.
            single = at(gap(left + c, right + c), z)
            u, v = amplitude(c, N), amplitude(c[::-1], N)
            assert single == z*4*(13*v-2*u) and single != 0
            l, r = amplitude(c[:-1], N), amplitude(c[:-1][::-1], N)
            assert (-1)**k*u > 0 and (-1)**k*v > 0 and l*v < 0 and r*u < 0
            value = -c[-1]*l*v - N*r*u
            assert amplitude(fine, N) == value > 0
            assert at(gap(left + fine, right + fine), z) == 44*z*value
            if c == (2, 2):
                assert value == 24
            if k == 2:
                a, b = c
                assert gap(c, (N,)) == linear(Z, a+b+1)
                assert (at(trace(c), z) == 0) == (a == b == 2)
            count += 1
    print(count, "proper refinements checked through length 5. Every palindromic split breaks the tie.")


def powers():
    def matrix(word):
        a, b, c, d = 1, 0, 0, 1
        for n in word:
            a, b, c, d = (n-5)*a+c, (n-5)*b+d, c-5*a, d-5*b
        assert a+d == at(trace(word), -5)
        return a, b, c, d

    # Equal squares plus equal first traces imply equal traces of every power.
    assert matrix((2, 2)) == (4, -2, 10, -4)
    assert matrix((4,)) == (-1, 1, -5, 1)
    assert matrix((2,)*4) == matrix((4, 4)) == (-4, 0, 0, -4)
    for n in (2, 4, 5, 9, 13, 17):
        assert at(gap((2, 2, n), (4, n)), -5) == 5*n
    for k in range(17):
        assert at(trace((2,)*(2*k)), -5) == at(trace((4,)*k), -5)
    assert [at(trace(w), -5) for w in [(2, 2, 2), (4, 2)]] == [4, -6]
    print("Equal power traces at -5 separate after a common norm 2 extension, giving 4 and -6.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    repeat_swap()
    all_orders()
    mixed_odd()
    composite()
    same_endpoint()
    refinement()
    powers()
