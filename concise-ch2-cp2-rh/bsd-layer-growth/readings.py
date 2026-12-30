"""Exact finite diagnostics of the layer comparisons. Lean reads no samples."""
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "bsd-signed-growth/readings.py"))
base = previous["base"]
limit = base["LIMIT"]
clearing = lcm(*range(1, limit+1))
weights = (0,) + tuple(clearing//j for j in range(1, limit+1))
read = previous["read"]


def layers(row, t):
    """Add t to the mask before taking any divisor passes."""
    current = tuple(x if gcd(t, j) == 1 else 0 for j, x in enumerate(row))
    yield current
    for _ in range(4):
        new = [0]*len(current)
        for j in range(1, len(current)):
            for n in range(j, len(current), j):
                new[n] += current[j]
        current = tuple(new)
        yield current


def scans(row):
    scaled = tuple(w*x for w, x in zip(weights, row))
    return tuple(accumulate(scaled)), tuple(accumulate(map(abs, scaled)))


def columns(a, b):
    """Count signed identities and magnitude bounds separately by depth."""
    row = base["coefficients"](a, b)
    h = base["omitted"](a, b)
    signed = [0]*5
    upper = [0]*5
    for t in (1, 5, 7, 35):
        old = tuple(map(scans, layers(row, t)))
        for p in base["PRIMES"]:
            if p*p > limit:
                break
            if (h*t) % p == 0:
                continue
            for i, layer in enumerate(layers(row, p*t)):
                before, magnitude = old[i]
                after, changed = scans(layer)
                assert layer[p] == i
                for n in range(1, limit+1):
                    assert (p-i)*changed[n] <= p*magnitude[n], (a, b, t, p, i, n)
                    upper[i] += 1
                if row[p] + i != 0:
                    continue
                for j in range(1, limit//(p*p)+1):
                    n = p*p*j
                    assert p*after[n] == p*before[n] + i*before[p*j] + before[j], (
                        a, b, t, p, i, j)
                    signed[i] += 1
    return tuple(signed), tuple(upper)


def ratio(i, ps):
    """Accumulate both estimates with the same sequence of prime steps."""
    if i < 0:
        raise ValueError("Negative depth")
    t = phi = a = x = y = 1
    for p in ps:
        if p not in base["PRIMES"] or p < max(i+1, 2*i*(i+1)):
            raise ValueError("Prime outside the tested range for this depth")
        if t % p:
            phi *= p-1
            a *= p+1
            x *= p+1+i
            y *= p-i
        else:
            phi *= p
            a *= p
            x *= p
            y *= p
        t *= p
        assert t**3 <= phi*a*a
        assert a*t**3 <= (x*y)**2
    return t, phi, a, x, y


if __name__ == "__main__":
    print("Counts by divisor depth 0 through 4, with endpoints through", limit)
    for pair in [(0, 8), (-1, 0), (1, 1), (-5, 6), (7, 1)]:
        signed, upper = columns(*pair)
        print(pair, "signed identities", signed, "magnitude bounds", upper)
    ps = (5, 19, 5)
    assert all(base["coefficients"](7, 1)[p] == -1 for p in ps)
    print("A=7 B=1 depth 1, primes 5 19 5, t phi a x y", *ratio(1, ps))
    print("A B depth p m n first T m|T| magnitude n²")
    for a, i, p, m, n in [(1, 0, 17, 50, 867), (1, 1, 19, 100, 722),
                          (1, 2, 11, 2, 968), (7, 1, 19, 20, 722)]:
        row = tuple(base["layers"](a, 1))[i]
        first = sum(row[:n+1])
        total, cost, magnitude, square = read(a, 1, i, m, n)
        assert row[p] == 0 and n % (p*p) == 0
        assert square < cost <= magnitude and m*abs(first) <= magnitude
        print(a, 1, i, p, m, n, first, total, cost, magnitude, square)
