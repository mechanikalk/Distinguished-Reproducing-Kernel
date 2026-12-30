"""Two local deletions inside one existing line span. No examples are inputs to Lean."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

positions = run_path(str(Path(__file__).resolve().parents[1] / "bsd-positions/readings.py"))
scan = positions["scan"]
residue = positions["residue"]
G = (Fraction(2), Fraction(4))


def tangent(point):
    """Check the repeated intersection in BULine. Closure retains the abscissa."""
    x, y = point
    assert y*y == x**3+8 and y
    m = 3*x*x/(2*y)
    b = y-m*x
    a = m*m-2*x
    c = -(m*a+b)
    assert m*x+b == y and m*a+b == -c and c*c == a**3+8
    assert x+x+a == m*m and 2*m*y == 3*x*x
    return a, c


def index(point, p):
    x, y = point
    return 1 + residue(x, p) + p*residue(y, p)


def observe(p, hits, totals, earlier, candidate):
    """Require both signs among the surviving cells at the same prime."""
    old = {index(point, p) for point in earlier}
    assert len(old) == len(earlier) and old <= hits
    left = hits-old
    first, second = totals[len(old):len(old)+2]
    assert first[p]-2*first[p-1]+first[p-2] == p-len(left)
    x, y = candidate
    t, u = index(candidate, p), index((x, -y), p)
    assert t in hits and u in hits and t != u
    for a, c, d, lower, upper, r, s in positions["pairs"](left, p):
        if {lower, upper} == {t, u}:
            assert a == residue(x, p) and upper-lower == r-s == p*d
            assert second[p]-2*second[p-1]+second[p-2] == p-(len(left)-1)
            q = d if t == upper else -d
            assert q % p == residue(2*y, p) != 0
            return lower, upper, r, s, q
    return None


def check(show=False):
    # Each next abscissa was forced by two copies of the preceding one.
    # Neither adjoining it nor changing its sign can enlarge that line span.
    two = tangent(G)
    four = tangent(two)
    eight = tangent(four)
    assert len({G[0], two[0], four[0], eight[0]}) == 4
    for x, y in (two, four, eight):
        assert x.denominator % 2 == 0 and (2*y).denominator % 2 == 0
    totals = [scan["totals"](row) for row in scan["layers"](0, 8)[:4]]
    seen = blocked = 0
    if show:
        print("G", *G)
        print("2G", *two)
        print("4G", *four)
        print("p, earlier list, inserted, candidate, lower and upper positions, remaining sums, signed width")
    for p in (37, 41, 43, 47):
        assert scan["general"]["omitted"](0, 8) % p
        hits = positions["cells"](0, 8, p)
        for seed, first, second, k in ((G, two, four, 1), (two, four, eight, 2)):
            assert len({residue(x, p) for x, _ in (seed, first, second)}) == 3
            for point, other, i, j in ((first, second, 2*k, 4*k), (second, first, 4*k, 2*k)):
                before = observe(p, hits, totals, [seed], point)
                after = observe(p, hits, totals, [seed, other], point)
                assert before and after
                t, u, r, s, q = before
                removed = index(other, p)
                assert after == (t, u, r-removed, s-removed, q)
                seen += 1
                if show and p in (37, 43):
                    print(p, "G" if k == 1 else "2G", f"{j}G", f"{i}G", *after)
                x, y = point
                for same_column in ((x, y), (x, -y)):
                    assert observe(p, hits, totals, [seed, same_column], point) is None
                    blocked += 1
    if show:
        print("Ordered comparisons before and after a different insertion, blocked same-column attempts")
        print(seen, blocked)
    return seen, blocked


def transfer(show=False):
    """Use the same ordinate and layer across distinct primes and lists."""
    from itertools import accumulate
    compared = 0
    buckets = {}
    A, B = -7, 10
    U, V, W = ((Fraction(x), Fraction(y)) for x, y in ((1, 2), (-1, 4), (3, 4)))
    row_sets = scan["layers"](A, B)
    for p in (p for p in scan["PRIMES"] if p <= 359):
        if scan["general"]["omitted"](A, B) % p == 0:
            continue
        hits = positions["cells"](A, B, p)
        for marks in ((), (U,), (V,), (U, V), (U, W)):
            old = {index(point, p) for point in marks}
            depth = len(marks)
            if len(old) != depth or len({residue(x, p) for x, _ in marks}) != depth:
                continue
            assert old <= hits
            H = row_sets[depth]
            first, total = tuple(accumulate(H)), scan["totals"](H)
            assert H[p] == p-len(hits-old)
            for a, c, d, *_ in positions["pairs"](hits-old, p):
                n = p*c+a
                stride = sum((n+1-p*i)*H[i] for i in range(1, c+1))
                assert p*total[c]-stride == (p-a-1)*first[c]
                for k in (1, 2, 5, 11):
                    if 4*k*abs(first[c]) > c*c:
                        continue
                    cases = buckets.setdefault((depth, c, k, total[c]), [])
                    cases.append((p, marks, d, abs(d*stride), n*n))
    wins = [0, 0, 0]
    for (depth, c, k, total), cases in buckets.items():
        if 2*k*abs(total) <= c*c:
            assert all(k*value <= nn for _, _, _, value, nn in cases)
        for p, marks, d, value, nn in cases:
            if p <= 2*d and 32*k*value <= nn:
                wins[depth] += 1
                assert 2*k*abs(total) <= c*c
                for q, other, _, value2, nn2 in cases:
                    assert k*value2 <= nn2
                    if p != q and marks != other:
                        compared += 1
    if show:
        print("Successful wide observations by depth and cross-prime comparisons with changed lists")
        print(wins, compared)
    return wins, compared


def changes(show=False):
    """Delete the p multiples before the divisor passes. Check every
    endpoint through min(p cubed, LIMIT) with exact integer sums."""
    from itertools import accumulate
    stride = run_path(str(Path(__file__).resolve().parents[1] / "bsd-moving-prime/readings.py"))["stride"]
    counts = dict(endpoints=0, quadratic=0, leading=0, balanced=0, bounded=0)
    for A, B in scan["CURVES"]:
        rows = scan["layers"](A, B)[:4]
        for p in (p for p in scan["PRIMES"] if p <= 31):
            if scan["general"]["omitted"](A, B) % p == 0:
                continue
            count = len(positions["cells"](A, B, p)) + 1
            a = rows[0][p]
            assert count + a == p+1
            omitted = [v if i % p else 0 for i, v in enumerate(rows[0])]
            for depth, row in enumerate(rows):
                if depth:
                    omitted = scan["full"](omitted)
                P = tuple(accumulate(row))
                T, H = map(scan["totals"], (row, omitted))
                U, V = (scan["totals"](stride(row, q)) for q in (p, p*p))
                ready = [k for k in (1, 2, 5) if all(
                    2*k*abs(P[i]) <= i*p for i in range(1, p+1))]
                for n in range(1, min(p**3, scan["LIMIT"])+1):
                    c, d = divmod(n, p)
                    delta = T[n]-H[n]
                    assert delta + p*V[n] == a*U[n]
                    error = p*V[n] + a*(p-1-d)*P[c]
                    assert delta + error == a*p*T[c]
                    counts["endpoints"] += 1
                    for k in ready:
                        assert 2*k*p*abs(V[n]) <= n*n
                        counts["quadratic"] += 1
                        if c and 2*k*abs(P[c]) <= c*c:
                            assert k*abs(error) <= n*n
                            counts["leading"] += 1
                        if count == p+1:
                            assert k*abs(delta) <= n*n
                            counts["balanced"] += 1
                        if n <= p*p and abs(a) <= 1:
                            assert k*abs(delta) <= n*n
                            counts["bounded"] += 1
    if show:
        print("Omission identities and comparisons with finite first-sum checks")
        print(counts)
    return counts


if __name__ == "__main__":
    check(True)
    transfer(True)
    changes(True)
