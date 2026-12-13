"""Projective dynamics at fixed p for three different ordinary traces.

Only the middle trace is P-256. The comparison uses Frobenius polynomials
and the same quadratic coordinates. It does not construct new curves.
"""
from collections import Counter

from check_projective_labels import P, T, mul, norm, normalize, phase


def valuation(z):
    assert z
    v = 0
    while z % 3 == 0:
        z //= 3
        v += 1
    return v


def compare(t, r):
    q = 3**r
    d = 4*P - t*t
    assert 0 < t < P and d > 0 and d % 9 == 3
    s, = (i for i in range(1, q, 3) if (i*i - d//3) % q == 0)
    half = pow(2, -1, q)
    pi = (t*half % q, -s*half % q)
    assert norm(pi, q) == P % q
    lam = phase(pi, q)
    assert lam[0] % 3 == 1 and norm(lam, q) == 1
    # The two charts are disjoint. This compares actual cycle lengths
    # with the predicted order from the cubic coefficient.
    e = valuation(t*t-P)
    result = []
    for chart in (0, 1):
        remaining = ({(1, b) for b in range(q)} if chart == 0 else
                     {(a, 1) for a in range(0, q, 3)})
        counts = Counter()
        while remaining:
            x = start = next(iter(remaining))
            period = 0
            while x in remaining:
                remaining.remove(x)
                period += 1
                x = normalize(mul(lam, x, q), q)
            assert x == start
            counts[period] += 1
        size = q if chart == 0 else q//3
        length = 1 if chart == 1 and r == 1 else 3**max(1, r+1-e-chart)
        assert counts == {length: size//length}
        result.append(size//length)
    if r >= e+1:
        assert result == [3**(e-1)]*2
    return sum(result)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled.")
    x = 2**32
    assert P == x**8-x**7+x**6+x**3-1
    assert valuation(P-4) == 4
    print("trace offset | v3(trace^2-p) | projective cycle counts r=1..7")
    for delta in (18, 0, 54):
        t = T+delta
        print(f"{delta:+d} | {valuation(t*t-P)} | {[compare(t, r) for r in range(1,8)]}")

