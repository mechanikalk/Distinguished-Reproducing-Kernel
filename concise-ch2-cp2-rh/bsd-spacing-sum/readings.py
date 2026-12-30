"""Finite checks on the original double totals, separate from the Lean proof."""
from bisect import bisect_right
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-joint-window/readings.py"))
observe = prior["observe"]
spacing = prior["spacing"]
PRIMES = prior["previous"]["PRIMES"]
SAMPLES = prior["previous"]["SAMPLES"]


def support(limit):
    return lcm(*range(1, limit+1))


def eligible(h, n):
    return [s for s in range(2, n+1) if gcd(h, s) == 1]


def score(run):
    return sum(s*x for s, x in run)


def alternating(n, terms):
    """Exchange the two sequences when returning from each half."""
    if n < 2:
        return [], []
    mid = n//2
    first, second = alternating(mid, terms)
    s, x = max(((s, terms[s]) for s in range(mid+1, n+1) if s in terms),
               key=lambda pair: pair[1], default=(0, 0))
    if x > 0:
        second.append((s, x))
    return second, first


def verify_run(data, n, k, h, run):
    end = 0
    for s, x in run:
        assert max(2, 2*end) <= s <= n and gcd(h, s) == 1
        assert x == k*spacing(data, n, s) and x > 0
        q = n//s
        i = max((q-1, q), key=lambda j: k*data[j][0])
        assert 0 < i and s*i <= n and x <= s*k*data[i][0]
        end = s


def best(terms):
    """Independent maximization over all lists whose spacings at least double."""
    indices = sorted(terms)
    values = [0]
    for s in indices:
        values.append(max(values[-1], s*terms[s]+values[bisect_right(indices, s//2)]))
    return values[-1]


def check(data, n, k, h, c, spacings):
    # The prefix proof uses only the finite density bound through n.
    # Include the unit when counting survivors, then separate its signed term.
    assert all(c*i <= s for i, s in enumerate(spacings, 2) if s <= n)
    terms = {s: k*spacing(data, n, s) for s in spacings if s <= n}
    first, second = alternating(n, terms)
    for run in (first, second):
        verify_run(data, n, k, h, run)
    assert not second or 2*second[-1][0] <= n
    assert c*sum(terms.values()) <= 2*(score(first)+score(second))
    winning = max((first, second), key=score)
    assert score(winning) <= best(terms)
    return winning


def filtered(data, n, h):
    return data[n][0] + sum(spacing(data, n, s) for s in eligible(h, n))


def cases():
    for a, b in SAMPLES:
        data = observe(a, b)
        for limit in (211, 311, 503):
            h = support(limit)
            active = eligible(h, len(data)-1)
            for n in range(limit+1, len(data)):
                u = data[n][0]
                if not u:
                    continue
                m = n*n//abs(u)+1
                v = u + sum(spacing(data, n, s) for s in active if s <= n)
                if 2*m*abs(v) <= n*n:
                    k = -m if u > 0 else m
                    run = check(data, n, k, h, 8, active)
                    assert score(run) > n*n
                    yield a, b, limit, n, u, v, m, run


def same_grid():
    """Compare two layers on the actual primes in one two-term sequence."""
    a, b, n, m = -1, 0, 892, 278
    data = observe(a, b)
    h = support(211)*prod(p for p in PRIMES if 223 < p <= 661)
    active = eligible(h, n)
    u, _, w = data[n]
    v = filtered(data, n, h)
    assert 2*m*abs(v) <= n*n < -m*u
    run = check(data, n, m, h, 8, active)
    assert score(run) > n*n
    grids = []
    for p, x in run:
        assert p in PRIMES and prior["previous"]["omitted"](a, b) % p
        c = prior["previous"]["count"](a, b, p)-1
        jumps = tuple(data[p][i]-2*data[p-1][i]+data[p-2][i] for i in (0, 2))
        assert c+jumps[0] == p and c+jumps[1] == p+1
        grids.append((p, c, *jumps))
    return (n, m, u, w, v), run, grids


if __name__ == "__main__":
    examples = list(cases())
    print("Finite comparisons at r = 1 on four original coefficient rows")
    print("Excluded primes up to 211, 311 or 503, indices through 1000")
    print("Cases with a lower failure and a small filtered pass", len(examples))
    for a, b, limit, n, u, v, m, run in examples:
        if limit == 211 and a == -1 and b == 1 and n == 567:
            print("A, B, limit, n, m", a, b, limit, n, m)
            print("Original total, filtered total", u, v)
            print("Twice filtered magnitude scaled by m, square, original magnitude scaled by m",
                  2*m*abs(v), n*n, m*abs(u))
            print("Spacings and signed contributions scaled by m", run)
            print("Weighted sum", score(run))

    row, run, grids = same_grid()
    print("A = -1, B = 0, excluding primes up to 211 and in (223, 661]")
    print("n, m, original, next, filtered next", row)
    print("Selected spacings and scaled contributions", run, "weighted sum", score(run))
    print("Prime, affine count, jumps before and after one divisor pass", grids)
