"""Finite cancellation checks on the original rows, independent of Lean."""
from itertools import accumulate
from pathlib import Path
from runpy import run_path


scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
CASES = ((0, 8, 5), (-1, 0, 7))


def verify(verbose=False):
    checks = dict(layers=0, flips=0, divisible=0, savings=0, bounds=0)
    for a, b, p in CASES:
        mask = scans["general"]["omitted"](a, b)
        assert p in scans["PRIMES"] and mask % p, (a, b, p, mask)
        rows = scans["layers"](a, b)
        assert scans["general"]["count"](a, b, p) == p + 1 and rows[0][p] == 0
        d = p * p
        for depth, row in enumerate(rows[:2]):
            signed = scans["totals"](row)
            first = tuple(accumulate(map(abs, row)))
            absolute = tuple(accumulate(first))
            cancelled = tuple(h - abs(t) for h, t in zip(absolute, signed))
            positive = scans["totals"](max(x, 0) for x in row)
            negative = scans["totals"](max(-x, 0) for x in row)
            assert cancelled == tuple(2 * min(u, v) for u, v in zip(positive, negative))
            last = (len(row) - 1) // d
            assert last >= p
            for n in range(1, last + 1):
                key = a, b, p, depth, n
                x, y = row[n], row[d * n]
                # After one divisor pass the correction is the same
                # row at the cofactor left after removing every p.
                cofactor = n
                while cofactor % p == 0:
                    cofactor //= p
                assert y + p * x == (row[cofactor] if depth else 0), key
                assert x * y <= 0 and abs(x) <= abs(y), key
                checks["flips"] += 1
                checks["divisible"] += n % p == 0
                assert absolute[n] <= cancelled[d * n], key
                checks["savings"] += 1
                if 2 * n <= last:
                    assert n * first[n] <= absolute[2 * n] <= cancelled[2 * d * n], key
                    checks["bounds"] += 1
            checks["layers"] += 1
            if verbose:
                end = d * last
                print(f"A={a:2} B={b:2} p={p} depth={depth} n={last} "
                      f"absolute({last})={absolute[last]} signed({end})={signed[end]} "
                      f"absolute({end})={absolute[end]} cancelled({end})={cancelled[end]}")
    return checks


if __name__ == "__main__":
    print(verify(verbose=True))
