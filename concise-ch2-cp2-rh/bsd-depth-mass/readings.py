"""Exact finite diagnostics for the prime step and the depth comparison."""
from itertools import accumulate
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
PRIMES = scans["PRIMES"]
LIMIT = isqrt(scans["LIMIT"])
CLEAR = lcm(*range(1, LIMIT**2 + 1))


def readings(G, t):
    """Compute U_t(x) and V_t(x) directly at x and x² with one clearing."""
    weights = [0] + [CLEAR // n if gcd(n, t) == 1 else 0
                     for n in range(1, LIMIT**2 + 1)]
    U = list(accumulate(weights[:LIMIT + 1]))
    mass = list(accumulate(w * abs(c) for w, c in zip(weights, G)))
    return U, [mass[x*x] for x in range(LIMIT + 1)]


def one_point_comparison(verbose):
    """Use the two positions of BClPair, keeping the prime and layer fixed."""
    p = 11
    F, G = scans["layers"](0, 8)[:2]
    cells = {1 + x + p*y for x in range(p) for y in range(p)
             if (y*y - x**3 - 8) % p == 0}
    points = ((-7 * pow(4, -1, p) % p, 13 * pow(8, -1, p) % p), (p-2, 0))
    signed = scans["totals"](G)
    absolute = scans["totals"](map(abs, G))
    jump = signed[p] - 2*signed[p-1] + signed[p-2]
    assert F[p] == 0 and G[p*p] == 1-p and jump == G[p] == 1
    assert len(cells) == p and absolute[p*p] > abs(signed[p*p])
    results = []
    for x, y in points:
        mark = 1 + x + p*y
        rest = cells - {mark}
        assert mark in cells and len(rest) + jump == p
        results.append((len(rest), sum(rest)))
        if verbose:
            print("point", (x, y), "position", mark, "remaining count and sum", results[-1])
    assert results[0][0] == results[1][0] and results[0][1] != results[1][1]
    if verbose:
        print("depth 1 p", p, "jump", jump, "G(p²)", G[p*p], "signed", signed[p*p],
              "absolute", absolute[p*p], "loss", absolute[p*p]-abs(signed[p*p]))


def check(verbose=False):
    one_point_comparison(verbose)
    counts = dict(comparisons=0, steps=0, squares=0, shifted=0)
    for a, b in scans["CURVES"]:
        h = scans["general"]["omitted"](a, b)
        rows = scans["layers"](a, b)
        for i, G in enumerate(rows):
            L = 2*(i*i + 1)
            if L > LIMIT:
                break
            t = h * prod(p for p in PRIMES if p <= L)
            U, V = readings(G, t)
            for j in range(L, LIMIT + 1):
                for x in range(1, LIMIT + 1):
                    assert j*U[x] <= (j+L)*V[x], (a, b, i, j, x)
                    counts["comparisons"] += 1
                p = j + 1
                if p > LIMIT or p not in PRIMES or t % p == 0:
                    continue
                g = p*t
                Ug, Vg = readings(G, g)
                if G[p] == 0:
                    assert abs(G[p*p]) >= p - i*i
                    counts["squares"] += 1
                    if i > 0:
                        assert rows[0][p] == -i
                        counts["shifted"] += 1
                        if verbose:
                            print("curve", (a, b), "depth", i, "p", p, "F(p)", rows[0][p],
                                  "G(p)", G[p], "G(p²)", G[p*p])
                for x in range(p, LIMIT + 1):
                    y = x // p
                    assert p*U[x] == p*Ug[x] + U[y]
                    assert Ug[y] <= U[y] <= U[x]
                    assert p*U[y] <= p*Ug[y] + U[y]
                    assert p*p*V[x] >= p*p*Vg[x] + (p-i*i)*Vg[y]
                    assert p*Ug[x] <= (p+L)*Vg[x] and p*Ug[y] <= (p+L)*Vg[y]
                    counts["steps"] += 1
                t, U, V = g, Ug, Vg
    assert all(counts.values())
    if verbose:
        print(counts)
    return counts


if __name__ == "__main__":
    check(True)
