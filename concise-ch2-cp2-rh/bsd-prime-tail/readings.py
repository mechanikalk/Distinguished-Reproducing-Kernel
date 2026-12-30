"""Exact finite checks of the prime cut and signed totals, independent of Lean."""
from bisect import bisect_right
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path

reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = reader["LIMIT"]
PRIMES = reader["PRIMES"]
CURVES = ((0, 8), *reader["SAMPLES"])
SCALES = (1, 7, 100)


def cut(n):
    return 1 + isqrt(n) + 4*bisect_right(PRIMES, n)


def spaced(g, n, d):
    return sum((n+1-d*a)*g[a] for a in range(1, n//d+1))


def larger_columns(n=1_000_000):
    """Only the very short initial row enters the large-prime columns.
    No large-endpoint point counts or full totals are inferred here.
    """
    prime = bytearray([1]) * (n+1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-p*p)//p+1)
    r = isqrt(n)+1+4*sum(prime)
    tail = [p for p in range(r+1, n+1) if prime[p]]
    q = n//tail[0]
    assert 3 <= q <= LIMIT
    checked = 0
    for g in reader["layers"](0, 8):
        prefix = tuple(accumulate(accumulate(g[:q+1])))
        mass = 0
        for p in tail:
            a, b = divmod(n, p)
            u = spaced(g, n, p)
            assert u == (b+1)*prefix[a] + (p-b-1)*prefix[a-1]
            mass += abs(u)
            checked += 1
        for m in SCALES:
            k = max((m*abs(prefix[d])+d*d-1)//(d*d) for d in range(1, q+1))
            assert 4*m*mass <= k*n*n
    print("At n =", n, "cut =", r, "largest cofactor =", q, "interpolations =", checked)
    return r, q, checked


def inspect():
    largest = [1]*(LIMIT+1)
    for p in PRIMES:
        for i in range(p, LIMIT+1, p):
            largest[i] = p

    tails = []
    for n in range(1, LIMIT+1):
        r = cut(n)
        assert n < r*r and 4*bisect_right(PRIMES, n) < r
        primes = [p for p in PRIMES if r < p <= n]
        tails.append(primes)
    nonempty = sum(bool(ps) for ps in tails)
    assert 0 < nonempty < LIMIT and len(tails[-1]) > 1
    cofactor = max(n//p for n, ps in enumerate(tails, 1) for p in ps)
    print("Endpoints 1 through", LIMIT, "with", nonempty, "nonempty prime tails")
    print("Largest cofactor in the prime tails", cofactor)
    print("At n =", LIMIT, "cut =", cut(LIMIT), "tail primes =", len(tails[-1]))
    print("A B depth T S L_G L_C L_I L_1 V")
    checks = successors = 0
    for curve in CURVES:
        mask = reader["omitted"](*curve)
        previous = None
        for depth, g in enumerate(reader["layers"](*curve)):
            totals = tuple(accumulate(accumulate(g)))
            # k[m] only sees totals strictly before the current endpoint.
            k = {m: 0 for m in SCALES}
            for n, primes in enumerate(tails, 1):
                where = (*curve, depth, n)
                r = cut(n)
                smooth = [i for i in range(1, n+1) if largest[i] <= r]
                s = sum((n+1-i)*g[i] for i in smooth)
                t = totals[n]
                packet = [(p, spaced(g, n, p)) for p in primes]
                lg = sum(g[p]*u for p, u in packet)
                lc = sum((p-g[p])*u for p, u in packet)
                li = sum(p*u for p, u in packet)
                one = sum(u for _, u in packet)
                v = s + sum((g[p]-1)*u for p, u in packet)
                assert t == s + lg and lg + lc == li, where
                assert v == t - one, where
                assert all(p-g[p] == (reader["count"](*curve, p)-1 if mask % p else p)-depth
                           for p in primes), where
                if previous is not None:
                    assert v == sum(spaced(previous, n, d) for d in smooth), where
                    successors += 1
                mass = sum(abs(u) for _, u in packet)
                for m in SCALES:
                    assert 4*m*mass <= k[m]*n*n, (where, m, mass, k[m])
                    k[m] = max(k[m], (m*abs(t)+n*n-1)//(n*n))
                checks += 1
            assert mass > 0 and lg != 0 and one != 0, where
            print(*curve, depth, t, s, lg, lc, li, one, v)
            previous = g
    print("Checked", checks, "splits and", successors, "successor identities")
    print("Checked", checks*len(SCALES), "absolute bounds at scales", *SCALES)


if __name__ == "__main__":
    inspect()
    larger_columns()
