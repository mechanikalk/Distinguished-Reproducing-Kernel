"""Check the two scans and the prime grouping on finite cubic rows."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path

grid = run_path(str(Path(__file__).resolve().parents[1] / "bsd-square-grids/readings.py"))
rows, spacing = grid["rows"], grid["spacing"]
LIMIT, PRIMES = rows["LIMIT"], rows["PRIMES"]


def check(curve, i, r, n):
    """Return T, V, X, U, complete blocks, last blocks and their magnitude sum."""
    assert 0 <= n <= r*r <= LIMIT
    g, h = rows["layers"](*curve)[i:i+2]
    first = tuple(accumulate(h[:n+1]))
    total = rows["totals"](h[:n+1])
    used = set()
    x = u = past = end = mag = 0
    for p in PRIMES:
        if not r < p <= n:
            continue
        q, s = divmod(n, p)
        complete = p * total[q-1]
        last = (s+1) * first[q]
        group = spacing(h, n, p)
        ds = range(p, n+1, p)
        assert all(d not in used and d % (p*p) for d in ds)
        used.update(ds)
        assert group == sum(spacing(g, n, d) for d in ds)
        assert group == complete + last
        x += group
        u += abs(group)
        past += complete
        end += last
        mag += abs(last)
    v = sum(spacing(g, n, d) for d in range(1, n+1) if d not in used)
    assert total[n] == v + x == v + past + end
    assert abs(end) <= mag and abs(x) <= u
    return total[n], v, x, u, past, end, mag


if __name__ == "__main__":
    count = 0
    for curve in rows["CURVES"]:
        for depth in rows["DEPTHS"]:
            for r in range(1, isqrt(LIMIT)+1):
                for n in sorted({0, r, r+1, r*r//2, r*r-1, r*r}):
                    if n <= r*r:
                        check(curve, depth, r, n)
                        count += 1
    print(count, "finite decompositions checked")
    print("curve depth r n T V X U past end mag")
    for curve, r, n in [((-1, 1), 10, 100), ((-7, 10), 16, 220)]:
        print(curve, 0, r, n, *check(curve, 0, r, n))
    # p = 11, m = 7. Compare the same three positions under the same bound.
    change = []
    for n in (75, 76, 77):
        values = check((-1, 1), 0, 10, n)
        print((-1, 1), 0, 10, n, *values)
        assert 4*values[3] <= n*n
        change.append(values[2])
    x, y, z = change
    assert z - 2*y + x == rows["layers"](-1, 1)[1][7] == -3
    print("Recovered H(7)", z - 2*y + x)
