"""Finite checks for one pair of signs. No rank or growth assumption."""
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
A, B = -2, 36
X, U, D = 1, 1295, 6
primes = rows["PRIMES"]
mask = rows["general"]["omitted"](A, B)


def scan(row, p, n):
    """Double total at spacing p, including the first and last zero runs."""
    return sum(accumulate(row[m // p] if m % p == 0 else 0 for m in range(1, n + 1)))


def check():
    assert U**2 == X**3 + A*X*D**4 + B*D**6
    assert gcd(U, D) == gcd(X, D) == 1
    assert all(D % p == 0 for p in primes if p <= 4)
    layers = rows["layers"](A, B)
    obs = set()
    checked = 0
    verdicts = {}
    print("c gap p a n G(p) H(p) A_p(H;n) A_p(H(p·);n) full(k=3)")
    for c in range(2, 5):
        gap = D**3*c + U
        factors = [p for p in primes if gap % p == 0]
        rest = gap
        for p in factors:
            while rest % p == 0:
                rest //= p
            assert p > 8 and mask % p and p not in obs
            obs.add(p)
            x = X * pow(D**2, -1, p) % p
            y = U * pow(D**3, -1, p) % p
            assert (-y) % p == c and y > 4
            assert (x**3 + A*x + B - y**2) % p == 0
            assert [r for r in range(5) if (D**3*r + U) % p == 0] == [c]
        assert factors and rest == 1
        for p in factors:
            a = X * pow(D**2, -1, p) % p
            for i in range(3):
                g = layers[i]
                for j in range(4):
                    h = layers[i+j]
                    assert h[p] == g[p] + j
                    col = h[::p]
                    for N in range(5):
                        total = rows["totals"](h[:N+1])[-1]
                        actual = rows["totals"](col[:N+1])[-1]
                        assert actual == g[p]*total + j*total
                        checked += 1
                    # For the larger primes only the low ordinate fits the saved row.
                    for r in ((c, p-c) if p*p <= rows["LIMIT"] else (c,)):
                        n = p*r + a
                        assert n < p*p and n <= rows["LIMIT"]
                        v, u = scan(h, p, n), scan(col, p, n)
                        assert v == sum((n + 1 - p*q)*h[q] for q in range(1, r+1))
                        assert u == g[p]*v + j*v
                        assert u == sum((n + 1 - m)*h[m] for m in range(p, n+1, p))
                        checked += 1
                        if i == 0 and j == 1 and r == c:
                            cells = [(x, y) for x in range(p) for y in range(p)
                                     if (x**3 + A*x + B - y*y) % p == 0]
                            assert (a, c) in cells and (a, p-c) in cells
                            cells.remove((a, c))
                            assert len(cells) + h[p] == p
                            assert u + len(cells)*v == p*v
                            assert 3*abs(v) <= n*n
                            verdicts[c, p] = 3*p*abs(v) <= n*n
                            print(c, gap, p, a, n, g[p], h[p], v, u, verdicts[c, p])
    assert not verdicts[2, 11] and verdicts[2, 157]
    print(len(obs), "distinct primes,", checked, "signed identities")


if __name__ == "__main__":
    check()
