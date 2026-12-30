"""Finite checks on y² = x³ + 8. No input to Lean."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path


prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-cell-loss/readings.py"))
base = prior["base"]
A, B = prior["A"], prior["B"]
POINTS = {**prior["POINTS"], "up": (1, 3), "down": (1, -3)}
PRIMES = [p for p in base["PRIMES"] if p <= 37 and base["omitted"](A, B) % p]


def growth(rows, totals):
    determinants = differences = intervals = 0
    for p in PRIMES:
        d = 1
        while p*d < len(rows[0]):
            d *= p
            if p*d < len(rows[0]):
                f = rows[0]
                assert f[d]**2 - f[d//p]*f[p*d] == d
                determinants += 1
            for prev, g in zip(rows, rows[1:]):
                assert g[d] - g[d//p] == prev[d]
                differences += 1

    # Fix the prime before the depth. For every sampled start, demand
    # the largest allowed integer k and locate the actual peak.
    for p in (5, 19, 23, 29):
        for i, (g, total) in enumerate(zip(rows, totals)):
            for n in range(1, 9):
                k = isqrt(n)
                d = 1
                while d < 16*n or abs(g[d]) <= 4*k:
                    d *= p
                    assert d < len(g)
                assert d <= 16*p**(4+2*i)*n
                assert total[d] - 2*total[d-1] + total[d-2] == g[d]
                a = next(j for j in range(d-2, d+1) if abs(total[j]) > k)
                assert n <= a <= d and d-a in (0, 1, 2)
                intervals += 1
                if (p, i, n) == (5, 0, 1):
                    print(f"Growth p={p} depth={i} n={n} k={k} power={d} a={a} T(a)={total[a]}")
    print(f"{determinants} determinants, {differences} divisor differences, "
          f"{intervals} interval witnesses at depths 0 to 4.")


def responses(rows, totals):
    checks = loud = quiet = 0
    sampled = {}
    for p in PRIMES:
        # Check these specific cells directly. These small primes need
        # not satisfy the sufficient width bound for the entire box.
        cells = {name: tuple(prior["residue"](z, p) for z in point)
                 for name, point in POINTS.items()}
        grid = {(x, y) for x in range(p) for y in range(p)
                if base["error"](A, B, x, y) % p == 0}
        left = grid - {cells["free"]}
        assert len(left) == prior["scan"](p, cells["free"])[0] == p-rows[0][p]-1
        if p == 11:
            assert cells["up"] == cells["free"]
        for name, cell in cells.items():
            point = base["error"](A, B, *POINTS[name]) == 0
            assert (cell in left) == (point and cell != cells["free"])

        # Independently omit multiples of p before any divisor passes.
        masked = [x if j % p else 0 for j, x in enumerate(rows[0])]
        for i, (g, total) in enumerate(zip(rows, totals)):
            if i:
                new = [0]*len(masked)
                for j in range(1, len(masked)):
                    for t in range(j, len(masked), j):
                        new[t] += masked[j]
                masked = new
            omitted = tuple(accumulate(accumulate(masked)))
            for a in range(1, len(g)//p):
                N = p*(a+1)-1
                def stride(q):
                    return sum((N+1-q*j)*g[j] for j in range(1, N//q+1))

                first, second = stride(p), stride(p*p)
                assert first == p*total[a]

                def read(remaining):
                    return total[N] - (p-len(remaining)-i)*first + p*second

                original = read(left)
                assert original == omitted[N] + (i-1)*first
                large = abs(first) > a*a
                for name, cell in cells.items():
                    value = read(left - {cell})
                    delta = original - value
                    assert delta == (first if cell in left else 0)
                    hit = abs(delta) > a*a
                    assert hit == (large and cell in left)
                    if large and (name == "free" or cell != cells["free"]):
                        assert (name == "free" or hit) == (base["error"](A, B, *POINTS[name]) == 0)
                    checks += 1
                    if p == 5 and i in (0, 1) and a in (5, 23) and name == "root":
                        sampled[i, a] = hit
                        print(f"Prefix free, insert root at p={p} depth={i} a={a} N={N} T={total[a]} "
                              f"U={original} V={value} delta={delta} threshold={a*a} hit={hit}")
                loud += large
                quiet += not large
    assert sampled == {(0, 5): False, (1, 5): True, (0, 23): True, (1, 23): False}
    assert loud and quiet
    print(f"{checks} insertions, {loud} responsive endpoints, {quiet} quiet endpoints.")


def check():
    rows = tuple(base["layers"](A, B))
    totals = [tuple(accumulate(accumulate(g))) for g in rows]
    growth(rows, totals)
    responses(rows, totals)


if __name__ == "__main__":
    check()
