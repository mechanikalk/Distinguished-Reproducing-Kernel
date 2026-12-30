"""Finite checks of signed list sizes on maximal grids. No input to Lean."""

from fractions import Fraction
from itertools import accumulate, product
from math import isqrt
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def points(a, b, p, r):
    """Test every common clearing in BCeIn against its actual grid cell."""
    assert all(p % d for d in range(2, isqrt(p) + 1)) and base["omitted"](a, b) % p
    assert max(abs(a), abs(b)) <= r
    assert 2*(r**3 + r**4) < p <= 2*((r+1)**3 + (r+1)**4)
    hits = {}
    for d in range(1, r+1):
        inv = pow(d, -1, p)
        for u, v in product(range(-r, r+1), repeat=2):
            x, y = u*inv % p, v*inv % p
            hit = (x**3 + a*x + b - y*y) % p == 0
            assert hit == (u**3 + a*u*d*d + b*d**3 == v*v*d)
            if hit:
                hits[Fraction(u, d), Fraction(v, d)] = 1 + x + p*y
    assert len(set(hits.values())) == len(hits)
    return set(hits)


def lines(pairs, r):
    """Enumerate lines d*y = m*x + b with one clearing for both coefficients."""
    rules = set()
    for d in range(1, r+1):
        for m in range(-r, r+1):
            groups = {}
            for x, y in pairs:
                b = d*y - m*x
                if b.denominator == 1 and abs(b) <= r:
                    groups.setdefault(b, set()).add(x)
            for group in groups.values():
                for x, u in product(group, repeat=2):
                    z = Fraction(m*m, d*d) - x - u
                    if z in group:
                        rules.add((x, u, z))
    return rules


def sizes(pairs, rules, seeds):
    """Close the observed seeds by BZkRead, then count the two signs separately."""
    reached = seeds & {x for x, _ in pairs}
    while True:
        more = {z for x, u, z in rules if x in reached and u in reached}
        if more <= reached:
            break
        reached.update(more)
    # Each distinct signed pair can be omitted or taken once.
    possible = {0}
    for x, _ in pairs:
        if x in reached:
            possible |= {n+1 for n in possible}
    return possible


def gain(old, new, c, k):
    assert max(old) <= c and max(new) <= c
    return all(n+k in new for n in old if n <= c)


def check():
    totals = [list(accumulate(accumulate(row))) for row in base["layers"](-1, 1)]
    results = []
    for r, p in enumerate((5, 53, 223, 641), 1):
        pairs = points(-1, 1, p, r)
        rules = lines(pairs, r)
        # The tangent y=x gives -1 from 1, then y=1 gives 0.
        assert (1, 1, -1) in rules and (1, -1, 0) in rules
        first, middle, last = [sizes(pairs, rules, s) for s in (set(), {-1}, {1})]
        c = sum((x**3 - x + 1 - y*y) % p == 0 for x in range(p) for y in range(p))
        jumps = tuple(t[p] - 2*t[p-1] + t[p-2] for t in totals)
        assert all(p+i-jump == c for i, jump in enumerate(jumps))
        assert tuple(map(max, (first, middle, last))) == (0, 2, 6)
        assert gain(first, middle, c, 2) and gain(middle, last, c, 3)
        assert not gain(first, middle, c, 3) and not gain(middle, last, c, 5)
        results.append((r, p, c, jumps))

    # The two larger grids use the direct affine count only. No totals at these primes.
    changes = []
    old = {0, Fraction(1, 4)}
    for r, p in ((23, 584027), (24, 691231)):
        pairs = points(-18, 9, p, r)
        rules = lines(pairs, r)
        c = base["count"](-18, 9, p) - 1
        before, after = [sizes(pairs, rules, s) for s in (old, old | {-3})]
        assert gain(before, after, c, 1) == (r == 23)
        assert ((9, 24) in pairs) == (r == 24)
        if r == 24:
            assert (0, 0, 9) in rules and (9, Fraction(1, 4), -3) in rules
        changes.append((r, p, c, max(before), max(after)))
    assert [x[-2:] for x in changes] == [(4, 8), (10, 10)]
    return results, changes


if __name__ == "__main__":
    fixed, transient = check()
    print("A=-1 B=1. Signed capacities 0, 2, 6. Radius, prime, affine count, jumps at depths 0 to 4")
    for row in fixed:
        print(*row)
    print("A=-18 B=9. Radius, prime, direct affine count, capacities before and after adding -3")
    for row in transient:
        print(*row)
