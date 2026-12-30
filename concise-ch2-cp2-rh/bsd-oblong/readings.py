"""Exact integer checks of the finite identities, separate from Lean."""
from math import isqrt
from pathlib import Path
from runpy import run_path


scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))


def weight(r, d):
    """Read the late spacings directly, including a zero at the cut."""
    N = r * (r + 1)
    return sum(N - k * d for k in range(r + 1, N // d + 1))


def tail(row, next_totals, r):
    N = r * (r + 1)
    front = sum((N - k * d) * row[d]
                for k in range(1, r + 1) for d in range(1, (N - 1) // k + 1))
    return next_totals[N - 1] - front


def recover(edges):
    """Use only signed differences and the fixed divisor weights."""
    z, result = 0, [0]
    for r, delta in enumerate(edges, 1):
        z, residual = divmod(delta + (r + 2)**2 * z, r * r)
        assert residual == 0
        earlier = sum(weight(r + 1, d) * result[d] for d in range(1, r))
        pivot = weight(r + 1, r)
        assert pivot > 0
        last, residual = divmod(z - earlier, pivot)
        assert residual == 0
        result.append(last)
    return tuple(result)


def verify(verbose=False):
    last = (isqrt(1 + 4 * (scans["LIMIT"] + 1)) - 1) // 2 - 1
    checks = dict(layers=0, edges=0, weights=0, exact=0, positive=0, negative=0)
    for r in range(1, last + 2):
        N = r * (r + 1)
        for d in range(1, r + 1):
            u = N % d
            assert 2 * d * weight(r, d) == N * (r - d) * (r + 1 - d) + u * (d - u)
            checks["weights"] += 1
    for A, B in scans["CURVES"]:
        rows = scans["layers"](A, B)
        for i, (row, successor) in enumerate(zip(rows, rows[1:])):
            sums, after = scans["totals"](row), scans["totals"](successor)
            previous = tail(row, after, 1)
            assert previous == 0
            edges = []
            for r in range(1, last + 1):
                z = tail(row, after, r + 1)
                c = r * (r + 1) * (r + 2)
                delta = r**2 * z - (r + 2)**2 * previous
                edges.append(delta)
                error = delta - c * sums[r]
                assert abs(error) <= 2 * c * sum(map(abs, row[1:r+1]))
                checks["edges"] += 1
                checks["exact" if not error else "positive" if error > 0 else "negative"] += 1
                previous = z
            assert edges[1] == 24 * (2 + i)
            assert recover(edges) == tuple(row[:last+1])
            checks["layers"] += 1
            if verbose:
                print(f"A={A:2}  B={B:2}  depth={i}  second={edges[1]:3}  recovered={last}")
    return checks


if __name__ == "__main__":
    print(verify(verbose=True))
