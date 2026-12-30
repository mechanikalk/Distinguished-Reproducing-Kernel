"""Finite checks of the same cubic columns and signed totals. No input to Lean."""

from functools import lru_cache
from itertools import accumulate, product
from math import gcd, prod
from pathlib import Path
from runpy import run_path


reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
limit = reader["LIMIT"]
curves = (*reader["SAMPLES"], (0, 8), (-7, 10))


@lru_cache(None)
def factors(n):
    """The sparse cutoff checks can use primes beyond the reader's table."""
    assert n >= 1
    pairs = []
    p = 2
    while p*p <= n:
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        if k:
            pairs.append((p, k))
        p += 1
    if n > 1:
        pairs.append((n, 1))
    return tuple(pairs)


@lru_cache(None)
def column(a, b, depth, p, exponent):
    if not exponent:
        return 1
    if depth:
        return sum(column(a, b, depth-1, p, j) for j in range(exponent+1))
    if reader["omitted"](a, b) % p == 0:
        return 0
    trace = p + 1 - reader["count"](a, b, p)
    u, v = 1, trace
    for _ in range(1, exponent):
        u, v = v, trace*v - p*u
    return v


def value(a, b, depth, n):
    return prod(column(a, b, depth, p, j) for p, j in factors(n))


def slots(a, b, depth, n, q):
    """Enumerate every live choice in each consecutive block of q exponents."""
    choices = []
    for p, j in factors(n):
        block = [p**k for k in range(q*(j-1)+1, q*j+1) if column(a, b, depth, p, k)]
        assert block
        choices.append(block)
    for selected in product(*choices):
        m = prod(selected)
        assert value(a, b, depth, m) and n**q % m == 0
        assert prod(p**((k+q-1)//q) for p, k in factors(m)) == n
        yield m


def check(a, b):
    h = reader["omitted"](a, b)
    rows = list(reader["layers"](a, b))
    for p in reader["PRIMES"]:
        if h % p == 0:
            continue
        r = p
        while r <= limit:
            assert rows[0][r]**2 == value(a, b, 0, r*r) + p*rows[0][r//p]**2
            r *= p
    images = descents = checks = 0
    for depth, row in enumerate(rows):
        q = 3 if depth else 2
        seen = {}
        for n in range(1, limit+1):
            assert value(a, b, depth, n) == row[n]
            if gcd(n, h) == 1:
                for m in slots(a, b, depth, n, q):
                    assert seen.setdefault(m, n) == n
                    images += 1
        # Check both scans directly through the reader's full finite range.
        signed = list(accumulate(accumulate(row)))
        absolute = list(accumulate(accumulate(map(abs, row))))
        loss = [x - abs(y) for x, y in zip(absolute, signed)]
        for d in range(1, limit+1):
            if row[d] >= 0:
                continue
            r = d
            for earlier in reversed(rows[:depth]):
                r = next(j for j in range(1, r+1) if r % j == 0 and earlier[j] < 0)
                assert d % r == 0
                descents += 1
            # For M, the largest admissible prefix in bul_rate is floor(M/(2d)).
            total = 0
            for M in range(2*d, limit+1):
                n, rem = divmod(M, 2*d)
                if not rem and gcd(n, d) == 1:
                    total += abs(row[n])
                L = total // (2*d)
                if L:
                    assert loss[M] >= L*M
                    checks += 1
    return images, descents, checks


def cutoff(depth, L):
    """Evaluate disjoint contributions at a cutoff too large for a full scan."""
    a, b, d = -1, 0, 5
    h = reader["omitted"](a, b)
    q = 3 if depth else 2
    assert value(a, b, depth, d) < 0
    M = 2*d*(2*d*(h*d+1)*L)**q
    terms = {}
    for j in range(1, 2*d*L+1):
        m = next(slots(a, b, depth, h*d*j+1, q))
        assert gcd(m, d) == 1 and 2*d*m <= M
        for k in (m, d*m):
            assert k not in terms
            terms[k] = (M+1-k)*value(a, b, depth, k)
        assert terms[m]*terms[d*m] < 0
    # Adding any omitted term can only increase one sign total. The loss
    # is twice the smaller sign total, so this certifies a lower bound.
    lower = sum(map(abs, terms.values())) - abs(sum(terms.values()))
    assert lower >= L*M
    print(f"Depth {depth}, L={L}, M={M}, loss >= {lower} from {len(terms)} entries")


if __name__ == "__main__":
    totals = tuple(map(sum, zip(*(check(a, b) for a, b in curves))))
    assert all(totals)
    print(f"{len(curves)} curves, depths 0 to 4, inputs 1 to {limit}")
    print("Live images, earlier negative divisors, positive full-scan rate checks", *totals)
    rows = list(reader["layers"](-1, 0))
    divisors = [(j, rows[0][j]) for j in range(1, 11) if 10 % j == 0]
    assert sum(v for j, v in divisors) == rows[1][10] == -1 and rows[0][10] == 0
    print("y²=x³−x, first pass at 10 =", rows[1][10], "from original entries", divisors)
    print("Depth, entry at 5, entry at 25, signed total at 1000, absolute total, loss")
    for depth, row in enumerate(rows):
        T = sum((limit+1-j)*row[j] for j in range(1, limit+1))
        A = sum((limit+1-j)*abs(row[j]) for j in range(1, limit+1))
        print(depth, row[5], row[25], T, A, A-abs(T))
    print("Cutoffs for y²=x³−x, d=5. Only the displayed lower bounds use sparse sums.")
    for depth in (0, 1):
        for L in (1, 2):
            cutoff(depth, L)
