"""Finite checks of two deletions and one fixed rational pair. Lean uses no sample data."""
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from runpy import run_path

scan = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
PRIMES = tuple(p for p in scan["PRIMES"] if p <= 97)
POINT = (Fraction(-7, 4), Fraction(13, 8))


def residue(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def cells(A, B, p):
    """Enumerate positions directly, independently of the coefficient calculation."""
    return {1 + a + p*c for a in range(p) for c in range(p)
            if (a**3 + A*a + B - c*c) % p == 0}


def pairs(left, p):
    """Remove one sign at a time, starting from the same set."""
    for t in sorted(left):
        c, a = divmod(t-1, p)
        if not 0 < 2*c < p:
            continue
        u = 1 + a + p*(p-c)
        if u not in left:
            continue
        lower, upper = left - {t}, left - {u}
        assert len(lower) == len(upper) == len(left)-1
        y, z = sum(lower), sum(upper)
        d, rem = divmod(y-z, p)
        assert rem == 0 and 0 < d == p-2*c
        assert t + p*d == u and y+t == z+u == sum(left)
        yield a, c, d, t, u, y, z


def compare(row, first, total, p, a, c, d):
    n = p*c+a
    # Read the actual weighted stride before comparing it to the two scans.
    v = sum((n+1-p*j)*row[j] for j in range(1, n//p+1))
    P, T = first[c], total[c]
    assert p*T-v == (p-1-a)*P
    assert d*p*T-d*v == d*(p-1-a)*P
    assert p*v-d*v == 2*c*v
    assert (p > 4*c) == (2*d > p)
    for k in (1, 2, 5, 11):
        if k*abs(P) <= c*c:
            assert k*abs(d*p*T-d*v) <= n*n
        if 2*c*c <= p and k*(abs(T)+abs(P)) <= c**3:
            assert k*abs(p*v-d*v) <= n*n
        if 2*k*max(abs(T), abs(P)) <= c*c:
            assert k*d*abs(v) <= n*n
        if 2*d >= p and 16*k*d*abs(v) <= n*n and 2*k*abs(P) <= c*c:
            assert k*abs(T) <= c*c
    return v


def fixed(p, hits, observed):
    """Recover the signed difference from the lower sign, including reversed order."""
    x, y = POINT
    assert x**3+8 == y*y and x.denominator % 2 == 0
    a, pos, neg = (residue(r, p) for r in (x, y, -y))
    assert {1+a+p*pos, 1+a+p*neg} <= hits
    if pos == neg:
        assert p == 13 and pos == 0
        return None
    c = min(pos, neg)
    d, t, u, r, s = observed[a, c]
    q = d if c == neg else -d
    assert q == pos-neg and q % p == residue(2*y, p)
    if p > 26:
        assert 8*d >= p and 16*c >= p
    for v in (Fraction(0), Fraction(1), Fraction(-5), Fraction(2, 3), Fraction(-1, 5)):
        assert v.denominator % 2 == 1 and v != 2*y
        if v.denominator % p:
            assert (q % p == residue(v, p)) == ((2*y-v).numerator % p == 0)
    # A false candidate has the same two marks at 11 and loses them at 17.
    miss = y+11
    error = x**3+8-miss**2
    assert error != 0
    marked = {1+a+p*residue(v, p) for v in (miss, -miss)}
    assert (marked <= hits) == (error.numerator % p == 0)
    if p == 11:
        assert marked == {t, u}
        assert (a, c, d, q, t, u, r, s) == (1, 3, 5, -5, 35, 90, 634, 579)
    if p == 17:
        assert not marked <= hits
    return a, c, d, q, t, u, r, s


def check(show=False):
    grids = gaps = strides = fixed_pairs = 0
    signs = set()
    fixed_scans = []
    if show:
        print("Fixed (-7/4, 13/8) on y² = x³ + 8")
        print("p, abscissa, lower ordinate, width, oriented width, positions, remaining sums")
    for A, B in scan["CURVES"]:
        h = scan["general"]["omitted"](A, B)
        layers = scan["layers"](A, B)[:4]
        first = [tuple(accumulate(row)) for row in layers]
        totals = [tuple(accumulate(row)) for row in first]
        for p in PRIMES:
            if h % p == 0:
                continue
            hits = cells(A, B, p)
            examples = [set()]
            if (A, B) == (0, 8):
                # Earlier marks are only lists here. They need not pass the span test.
                x, y = POINT
                examples += [{p-1}, {1+residue(x, p)+p*residue(y, p)}]
            for old in examples:
                assert old <= hits
                left = hits-old
                before, after = totals[len(old):len(old)+2]
                assert before[p]-2*before[p-1]+before[p-2] == p-len(left)
                assert after[p]-2*after[p-1]+after[p-2] == p-(len(left)-1)
                grids += 1
                observed = {}
                for a, c, d, t, u, r, s in pairs(left, p):
                    observed[a, c] = d, t, u, r, s
                    gaps += 1
                    for depth, (row, P, T) in enumerate(zip(layers, first, totals)):
                        v = compare(row, P, T, p, a, c, d)
                        if (A, B) == (0, 8) and not old and p in (11, 31) and depth == 0:
                            x, y = POINT
                            if a == residue(x, p) and c in (residue(y, p), residue(-y, p)):
                                fixed_scans.append((p, t-1, v, d*v, p*d*T[c], d*(p*T[c]-v)))
                        strides += 1
                if (A, B) == (0, 8) and not old:
                    obs = fixed(p, hits, observed)
                    if obs is not None:
                        fixed_pairs += 1
                        signs.add(obs[3] > 0)
                        if show and p in (11, 17, 31, 43, 97):
                            print(p, *obs)
    assert signs == {False, True}
    assert fixed_scans == [(11, 34, 24, 120, 165, 45),
                           (31, 316, -114, -1254, -2046, -792)]
    result = grids, gaps, strides, fixed_pairs
    if show:
        print("Depth zero. Prime, cut, stride, weighted stride, weighted total, discrepancy")
        for sample in fixed_scans:
            print(*sample)
        print("Marked grids, pairs of deletions, signed stride comparisons, fixed pairs")
        print(*result)
    return result


if __name__ == "__main__":
    check(True)
