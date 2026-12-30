"""Finite checks of actual rows. No numbers here are supplied to Lean."""
from itertools import accumulate
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
prior = run_path(str(ROOT / "bsd-prime-frequency/readings.py"))
reader = prior["reader"]
divide = prior["prior"]["divide"]
LIMIT, PRIMES = reader["LIMIT"], reader["PRIMES"]
CASES = (*prior["CASES"], (-7, 10))


def total(row):
    return list(accumulate(accumulate(row)))


def check():
    cuts = grids = paired = boundary = 0
    for a, b in CASES:
        mask = reader["omitted"](a, b)
        g = reader["coefficients"](a, b)
        earlier = []
        for i in range(5):
            mag = list(map(abs, g))
            first = list(accumulate(mag))
            cost = total(mag)
            loss = [u-abs(v) for u, v in zip(cost, total(g))]
            pos = total(max(t, 0) for t in g)
            neg = total(max(-t, 0) for t in g)
            earlier.append(loss)
            for n, c in enumerate(loss):
                assert c == 2*min(pos[n], neg[n])
                assert (c > 0) == (neg[n] > 0)
                if c:
                    assert all(row[n] > 0 for row in earlier)
                cuts += 1
            for p in PRIMES:
                if p*p > LIMIT:
                    break
                if mask % p == 0:
                    continue
                count = reader["count"](a, b, p)
                assert g[p]+count == 1+p+i
                # Least nonnegative slack allowed by the first comparison.
                slack = max(0, 1+p+i-count)
                if i*i+slack*slack == p:
                    boundary += 1
                if i*i+slack*slack < p:
                    assert min(g[p], g[p*p]) < 0
                    assert all(row[p*p] > 0 for row in earlier)
                    grids += 1
                d = p
                while 2*d <= LIMIT:
                    if g[d] < 0:
                        rough = [v if n % p else 0 for n, v in enumerate(mag)]
                        part, absolute = list(accumulate(rough)), total(rough)
                        for n in range(1, LIMIT//(2*d)+1):
                            m = 2*d*n
                            assert n*part[n] <= absolute[2*n] <= loss[m]
                            assert cost[m] <= m*first[m]
                            # Both comparisons at m. These finite ratios may
                            # depend on n. Uniformity is proved separately.
                            k = (n+part[n]-1)//part[n]
                            ell = (first[m]+part[n]-1)//part[n]
                            assert m*m <= (2*d)**2*k*loss[m]
                            assert cost[m] <= 2*d*ell*loss[m]
                            paired += 1
                    d *= p
            g = divide(g)
    return cuts, grids, paired, boundary


def example():
    g = reader["coefficients"](-1, 0)
    assert reader["count"](-1, 0, 11) == 12
    for depth in range(3):
        a = total(map(abs, g))[121]
        t = total(g)[121]
        yield depth, g[11], g[121], a, t, a-abs(t)
        g = divide(g)


def marks():
    """Same coefficient and loss, different marked positions."""
    previous = run_path(str(ROOT / "bsd-long/selection/example.py"))
    g = divide(reader["coefficients"](0, 8))
    assert reader["count"](0, 8, 5) == 6 and g[5] == 1 and g[25] == -4
    c = total(map(abs, g))[25] - abs(total(g)[25])
    assert c > 0
    for index, count, position_sum in previous["mark"](5):
        yield index, count, position_sum, g[5], g[25], c


if __name__ == "__main__":
    cuts, grids, paired, boundary = check()
    print(f"{len(CASES)} equations, depths 0 through 4, indices through {LIMIT}")
    print(f"{cuts} cuts, {grids} applicable grids, {paired} paired endpoints")
    print(f"{boundary} equality cases excluded by the strict square comparison")
    print("y² = x³ − x, p = 11, N = 12, endpoint 121")
    print("i G(11) G(121) A(121) T(121) C(121)")
    for entry in example():
        print(*entry)
    print("y² = x³ + 8, depth 1, p = 5")
    print("marked cell, remaining count, position sum, G(5), G(25), C(25)")
    for entry in marks():
        print(*entry)
