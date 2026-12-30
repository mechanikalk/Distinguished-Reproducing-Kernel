"""Compute finite proper and full passes independently of the Lean proofs."""
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "bsd-depth-return/readings.py"))
curves, reader = previous["curves"], previous["reader"]
limit, primes = reader["LIMIT"], reader["PRIMES"]
proper, full, totals = reader["proper"], reader["full"], reader["totals"]


def rows(a, b):
    """Enumerate the triangle i+j <= 8 with each stop test held fixed over j."""
    layers = reader["layers"](a, b)
    g = layers[0]
    w = (0,) + (1,) * limit
    for i in range(len(layers)):
        next_w = proper(w)
        stopped = tuple(x if not u else 0 for x, u in zip(w, next_w))
        h = g
        for j in range(len(layers)-i):
            if h != reader["difference"](layers, j, i):
                raise ValueError("Mixed pass is not the full forward difference")
            if any(h[n] != x for n, x in enumerate(w) if not next_w[n]):
                raise ValueError("Stopped entry changed under a full pass")
            yield i, j, h, stopped
            h = full(h)
        g, w = proper(g), next_w


def sample():
    count = jumps = 0
    negative = []
    for a, b in curves:
        f = reader["layers"](a, b)[0]
        for i, j, h, stopped in rows(a, b):
            r = 2**i
            t = totals(h)
            if any(t[:r]) or t[r] != 1:
                raise ValueError("Wrong first unit")
            count += 1
            for p in primes:
                m = r*p
                if m > limit:
                    break
                if p == 2:
                    continue
                jumps += 1
                if t[m] - 2*t[m-1] + t[m-2] != f[p] + i*i + j*(i+1):
                    raise ValueError("Wrong jump at a prime times the vertex count")
            n = next((n for n in range(r+1, limit+1) if t[n] < 0), None)
            if n is None:
                continue
            x = totals(stopped)[n]
            y = totals(tuple(c-w for c, w in zip(h, stopped)))[n]
            if not (x > 0 and x + y == t[n] < 0):
                raise ValueError("Failed signed balance")
            negative.append((a, b, i, j, r, n, x, y, t[n]))
    return count, jumps, negative


if __name__ == "__main__":
    count, jumps, negative = sample()
    print(len(curves), "equations,", count, "rows,", jumps, "prime jumps through", limit)
    print("A B i j first_unit first_negative stopped remainder total")
    for row in negative:
        print(*row)
    print("Finite checks only. No fade or independent chain inferred.")
