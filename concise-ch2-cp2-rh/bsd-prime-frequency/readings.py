"""Independent finite diagnostics. Nothing in this program enters Lean."""
from fractions import Fraction
from itertools import accumulate
from math import prod
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
prior = run_path(str(ROOT / "bsd-prefix-energy/readings.py"))
reader = prior["reader"]
LIMIT = reader["LIMIT"]
PRIMES = reader["PRIMES"]
CASES = (*reader["SAMPLES"], (0, 8), (25, 67))


def divisors(t):
    return [tuple(p for p in PRIMES if t % p and a % p == 0) if a else ()
            for a in range(LIMIT+1)]


def counts(t):
    """Direct counts and a second traversal by prime multiples."""
    hits = divisors(t)
    x = list(map(len, hits))
    s = list(accumulate(x))
    q = list(accumulate(u*u for u in x))
    for n in range(LIMIT+1):
        assert s[n] == sum(n//p for p in PRIMES if t % p)
        assert n*q[n] <= (n+s[n])*s[n]+s[n]*n
        if n in (0, 1, 5, 35, 49, 212, 997, 1000):
            across = 0
            for p in PRIMES:
                if not t % p:
                    continue
                b = n//p
                column = sum(x[p*j] for j in range(1, b+1))
                assert column == b+s[b]-b//p
                assert n*column <= s[n]+(n+s[n])*b
                across += column
            assert across == q[n]
    return hits, x, s, q


def check():
    """Compute witnesses for this finite range only."""
    checked = 0
    for a, b in CASES:
        h = reader["omitted"](a, b)
        _, x, s, _ = counts(h)
        g = reader["coefficients"](a, b)
        for depth in range(5):
            # The bounds c,d here are finite diagnostics, independent of
            # the witnesses proved in bpf_saving and bpf_mask.
            c = max(1, max((abs(y)+n-1)//n for n, y in enumerate(g) if n))
            d = max((x[n]*abs(y)+c*n-1)//(c*n) for n, y in enumerate(g) if n)
            k = 2*(d+1)*c
            for row in (g, tuple(map(abs, g))):
                first = list(accumulate(row))
                total = list(accumulate(first))
                mass = list(accumulate(map(abs, row)))
                swing = list(accumulate(map(abs, first)))
                assert total == prior["scan"](row)
                worst = Fraction(0)
                for n, freq in enumerate(s):
                    if n:
                        worst = max(worst, Fraction(swing[n], n))
                    assert abs(total[n]) <= swing[n]
                    assert freq*mass[n] <= k*n**3
                    # Check all earlier endpoints j by maximizing swing[j]/j.
                    assert freq*worst <= k*n**3
                    checked += 1
            g = prior["divide"](g)
    return checked


def selections():
    """At a fixed a, vary every subset of the prime divisors and every test."""
    checked = 0
    for primes in divisors(1)[1:]:
        subsets = {frozenset(p for j, p in enumerate(primes) if code & (1 << j))
                   for code in range(1 << len(primes))}
        # Every positive exclusion has the same local effect as one of
        # these products of divisors. The empty product is 1.
        exclusions = [prod(factors) for factors in subsets]
        available = {frozenset(p for p in primes if t % p) for t in exclusions}
        assert available == subsets
        for matches in subsets:
            for cap in range(len(primes)+1):
                allowed = all(len(keep) <= cap for keep in available if keep <= matches)
                assert allowed == (len(matches) <= cap)
                checked += 1
    return checked


def coverage():
    """Count matches for one signed pair, making no assertion about its span."""
    shallow = run_path(str(ROOT / "bsd-shallow/readings.py"))
    pair = (Fraction(-7, 4), Fraction(13, 8))
    assert reader["error"](0, 8, *pair) == 0
    h = reader["omitted"](0, 8)
    hits, x, s, q = counts(h)
    assert hits[35] == (5, 7) and hits[25] == (5,) and hits[175] == (5, 7)
    g = reader["coefficients"](0, 8)
    cells = {}
    for p in PRIMES:
        if h % p:
            u, v = shallow["reduce_pair"](pair, p)
            assert reader["error"](0, 8, u, v) % p == 0
            cells[p] = reader["count"](0, 8, p)-2
    print("y^2=x^3+8, single affine deletion at (-7/4,13/8)")
    print("Retained prime divisors at 25, 35, 175", hits[25], hits[35], hits[175])
    print("n, total incidences, ordered pairs, indices with 0, at most 1, at most 2")
    for n in (35, 100, 1000):
        print(n, s[n], q[n], *(sum(v <= r for v in x[1:n+1]) for r in range(3)))
    for depth in range(4):
        table = prior["scan"](g)
        k = table[2]-2
        assert k == depth
        good = {p for p, rest in cells.items()
                if rest+2**k+shallow["jump"](table, p) == 1+p+k}
        assert good == (set(cells) if depth == 1 else set())
        print("depth", depth, "retained prime matches", len(good),
              "signed total", table[-1], "magnitude total", prior["scan"](list(map(abs, g)))[-1])
        g = prior["divide"](g)
    # A cofinite test with the exceptional primes 2,3,5,7.
    for t in (1, 6, 35, 210):
        z = list(map(len, divisors(t)))
        for r in range(4):
            count = 0
            for n in range(1, LIMIT+1):
                count += z[n] <= r
                assert x[n] <= z[n]+t
                assert s[n]*count <= 2*(r+t+1)*n*n
    return len(cells)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute.")
    print("Checked endpoints across equations, depths and signs", check())
    print("Local tests across all subsets and caps", selections())
    print("Retained primes in the example", coverage())
