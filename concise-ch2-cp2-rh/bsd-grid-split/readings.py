"""Finite checks of cell removal and two splits of the same divisor total."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
from runpy import run_path

joint = run_path(str(Path(__file__).resolve().parents[1] / "bsd-joint-window/readings.py"))
reader = joint["previous"]
CURVE = (0, 8)
MASK = reader["omitted"](*CURVE)
MARKS = ((Fraction(-7, 4), Fraction(13, 8)), (-2, 0))


def position(point, p):
    if MASK % p == 0:
        return 0
    x, y = (v.numerator * pow(v.denominator, -1, p) % p for v in point)
    assert reader["error"](*CURVE, x, y) % p == 0
    return 1 + x + p*y


def removal(rows, p=11):
    hits = {1+x+p*y for y in range(p) for x in range(p)
            if reader["error"](*CURVE, x, y)**2 % p == 0}
    assert len(hits) + 1 == reader["count"](*CURVE, p)

    def area():
        return joint["total"](int(t in hits) for t in range(p*p+1))[-1]

    pairs = []
    for point in MARKS:
        assert reader["error"](*CURVE, *point) == 0
        assert p - len(hits) == rows[0][p]
        before, old_sum = area(), sum(hits)
        t = position(point, p)
        hits.remove(t)
        lost = before - area()
        assert old_sum - sum(hits) == t and t + lost == p*p + 1
        assert p - len(hits) == rows[1][p] == rows[0][p] + 1
        pairs.append((len(hits), sum(hits), t, lost))
        hits.add(t)
    assert pairs[0][0] == pairs[1][0] and pairs[0][1] != pairs[1][1]
    return pairs


def splits(g, h, point, n, m):
    assert 1 <= n < len(h) and m >= 1
    primes = [p for p in reader["PRIMES"] if p <= n]
    data = tuple(zip(joint["total"](g)))
    u = [0] + [joint["spacing"](data, n, d) for d in range(1, n+1)]
    target = joint["total"](h)[n]
    assert sum(u) == target
    weights = [0]*(n+1)
    largest = [0]*(n+1)
    prime_sum = outer = magnitude = 0
    k = max((abs(h[j])+j-1)//j for j in range(1, n+1))
    r = 1 + isqrt(max(n, m*k*n*len(primes)) - 1)
    for p in primes:
        # Read U_p(H;n) directly, independent of the spacing formula on G.
        v = sum((n+1-p*j)*h[j] for j in range(1, n//p+1))
        t = position(point, p)
        prime_sum += t*v
        for d in range(p, n+1, p):
            weights[d] += t
            largest[d] = p
        if p > r:
            outer += v
            magnitude += abs(v)
    rest = sum((n*n-weights[d])*u[d] for d in range(1, n+1))
    smooth = sum(u[d] for d in range(1, n+1) if largest[d] <= r)
    assert rest + prime_sum == n*n*target
    assert target - smooth == outer and m*magnitude <= n*n
    return k, r, target, rest, prime_sum, smooth, outer, m*magnitude


if __name__ == "__main__":
    rows = tuple(reader["layers"](*CURVE))
    print("y² = x³ + 8, comparing two first removals on the same grid")
    for point, (count, s, t, lost) in zip(MARKS, removal(rows)):
        print(f"p=11 point={point} left={count} sum={s} position={t} area lost={lost} check={t+lost}")
    for n, m in ((121, 1), (1000, 1), (1000, 2)):
        for point in MARKS:
            k, r, total, rest, part, smooth, outer, size = splits(*rows[:2], point, n, m)
            print(f"n={n} m={m} K={k} r={r} point={point} total={total} rest={rest} prime={part} "
                  f"smooth={smooth} outer={outer} m*absolute={size}")
