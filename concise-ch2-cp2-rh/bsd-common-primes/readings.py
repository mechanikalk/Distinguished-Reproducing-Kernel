"""Exact checks of the common prime reading. No conclusion about tails."""
from bisect import bisect_right
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path

LIMIT = 20000
PRIMES = [p for p in range(2, LIMIT+1) if all(p % i for i in range(2, isqrt(p)+1))]
CURVE = (0, 8)


def layers():
    # Use the original recurrence in a private copy of the reader at this limit.
    source = Path(__file__).resolve().parents[1] / "bsd-general/readings.py"
    reader = run_path(str(source))
    original = reader["coefficients"]
    original.__wrapped__.__globals__.update(LIMIT=LIMIT, PRIMES=PRIMES)
    row = original(*CURVE)
    for i in range(5):
        yield row
        if i < 4:
            next_row = [0]*(LIMIT+1)
            for d in range(1, LIMIT+1):
                for n in range(d, LIMIT+1, d):
                    next_row[n] += row[d]
            row = tuple(next_row)


def inspect():
    largest = [1]*(LIMIT+1)
    for p in PRIMES:
        for d in range(p, LIMIT+1, p):
            largest[d] = p
    rows = tuple(layers())
    f = rows[0]
    assert all(f[d] == 0 for d in (2, 3))
    assert len({row[2] for row in rows}) == len(rows)
    print("Curve", *CURVE)
    print("n r primes depth full inside restored change cofactor-two")
    checked = 0
    changes = []
    for n in [*range(1, 251), 1000, 10000, 15000, LIMIT]:
        r = 1 + isqrt(n) + 4*bisect_right(PRIMES, n)
        tail = [p for p in PRIMES if r < p <= n]
        assert n < r*r
        for i, row in enumerate(rows):
            assert row[2] == i
            # Never look up a depth-i coefficient beyond the permitted inputs in restored.
            inside = {d: row[d] for d in range(1, n+1) if largest[d] <= r}
            smooth = sum((n+1-d)*v for d, v in inside.items())
            columns = {p: sum((n+1-p*d)*inside[d] for d in range(1, n//p+1)) for p in tail}
            base = smooth + sum(f[p]*v for p, v in columns.items())
            full = sum((n+1-d)*row[d] for d in range(1, n+1))
            assert all(row[p] == f[p]+row[2] for p in tail)
            assert full == base + i*sum(columns.values())
            # Repeat the divisor passes directly with only smooth spacings.
            if n == LIMIT:
                if i == 0:
                    filtered = list(f)
                else:
                    new = [0]*(n+1)
                    for d in inside:
                        for m in range(1, n//d+1):
                            new[d*m] += filtered[m]
                    filtered = new
                assert base == sum((n+1-d)*filtered[d] for d in range(1, n+1))
            alt = sum((-1 if p % 4 == 1 else 1)*i*v for p, v in columns.items())
            assert abs(alt) <= i*sum(map(abs, columns.values()))
            second = sum((n+1-2*p)*row[2] for p in tail if 2*p <= n)
            if n >= 1000:
                print(n, r, len(tail), i, full, smooth, base, full-base, second)
            if n == LIMIT:
                changes.append((full, base, second))
            checked += 1
    assert all(t != b and c > 0 for t, b, c in changes[1:])
    assert n//tail[0] == 2
    unit = sum(n+1-p for p in tail)
    double = sum(n+1-2*p for p in tail if 2*p <= n)
    for depth, (full, base, second) in enumerate(changes):
        assert second == depth*double
        assert full-base == depth*unit + depth*depth*double
    print("At n =", n, "the difference is", unit, "* depth +", double, "* depth squared")
    print("Verified", checked, "identities. Final cutoff", r, "and largest cofactor", n//tail[0])
    return changes


def check_gain():
    # Use the exact maximum over the earlier endpoints sampled by interpolation.
    n = 1_000_000
    sieve = bytearray([1])*(n+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    r = 1 + isqrt(n) + 4*sum(sieve)
    tail = [p for p in range(r+1, n+1) if sieve[p]]
    q = n//tail[0]
    assert q == 3
    count = 0
    for row in layers():
        totals = list(accumulate(accumulate(row[:q+1])))
        x = max(range(1, q+1), key=lambda d: abs(totals[d])*(36//(d*d)))
        m, k = x*x, abs(totals[x])
        assert all(m*abs(totals[d]) <= k*d*d for d in range(1, q+1))
        for a in (2, 3):
            s = a*r
            assert a*sum(sieve[:s+1]) <= r and a*sum(sieve) <= s <= n
            first = last = 0
            for p in tail:
                u = sum((n+1-d*p)*row[d] for d in range(1, n//p+1))
                if p <= s:
                    first += abs(u)
                else:
                    last += abs(u)
            assert first and last and a*m*max(first, last) <= k*n*n
            count += 1
    print("Tested", count, "nonempty pairs of ranges with largest cofactor", q)
    return count


if __name__ == "__main__":
    inspect()
    check_gain()
